import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H4

open SimpleGraph Finset
/-! ### Triangular edge codes and kernel loops -/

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

/-! ### Rooted one-vertex extension -/

/-- `H` contains the sparse pattern `c`: every non-edge of the pattern goes to a non-edge. -/
private def Fit (c : ℕ × ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) : Prop :=
  ∃ f : Fin c.1 ↪ Fin k, ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false → ¬ H.Adj (f i) (f j)

/-- Triangle-free, avoids all patterns of `F`, and the first `b` vertices induce the graph `B`. -/
private structure Gd (b B : ℕ) (F : List (ℕ × ℕ)) {k : ℕ} (H : SimpleGraph (Fin k)) : Prop where
  tri : ∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → False
  av : ∀ c ∈ F, ¬ Fit c H
  bs : ∀ x y : Fin k, x.val < b → y.val < b → (H.Adj x y ↔ edgeBit B x.val y.val = true)

private theorem Gd.mono {b B k : ℕ} {F : List (ℕ × ℕ)} {H D : SimpleGraph (Fin k)} (h : Gd b B F H)
    (le : H ≤ D) (t : ∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False)
    (bs : ∀ x y : Fin k, x.val < b → y.val < b → D.Adj x y → H.Adj x y) : Gd b B F D where
  tri := t
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f, fun i j ne hb a => hf i j ne hb (le a)⟩
  bs := fun x y hx hy => ⟨fun a => (h.bs x y hx hy).mp (bs x y hx hy a), fun a => le ((h.bs x y hx hy).mpr a)⟩

private theorem Gd.permute {b B k : ℕ} {F : List (ℕ × ℕ)} {H : SimpleGraph (Fin k)} (h : Gd b B F H)
    (σ : Equiv.Perm (Fin k)) (fix : ∀ x : Fin k, x.val < b → σ x = x) : Gd b B F (H.comap σ) where
  tri := fun x y z a c d => h.tri _ _ _ a c d
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
  bs := fun x y hx hy => by
    rw [SimpleGraph.comap_adj, fix x hx, fix y hy]
    exact h.bs x y hx hy

/-- In a maximal graph, a non-edge outside the base has a common neighbour. -/
private theorem wit {b B k : ℕ} {F : List (ℕ × ℕ)} {H : SimpleGraph (Fin k)}
    (hm : Maximal (fun D : SimpleGraph (Fin k) => Gd b B F D) H) {x y : Fin k} (ne : x ≠ y)
    (nb : ¬ (x.val < b ∧ y.val < b)) (na : ¬ H.Adj x y) : ∃ z, H.Adj x z ∧ H.Adj y z := by
  by_contra no
  push Not at no
  let D : SimpleGraph (Fin k) :=
    { Adj := fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      symm := ⟨fun u v h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.loopless.irrefl u h
        · exact ne (h1.symm.trans h2)
        · exact ne (h2.symm.trans h1)⟩ }
  have le : H ≤ D := fun u v h => Or.inl h
  have hD : Gd b B F D := by
    refine hm.1.mono le ?_ ?_
    · have t := hm.1.tri
      have s : ∀ {u v}, H.Adj u v → H.Adj v u := fun h => h.symm
      have l : ∀ u, ¬ H.Adj u u := fun u => H.loopless.irrefl u
      intro u v w h1 h2 h3
      rcases h1 with h1 | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with h2 | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
        rcases h3 with h3 | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> subst_vars
      all_goals first
        | exact t _ _ _ h1 h2 h3
        | exact ne rfl
        | exact l _ (by assumption)
        | exact no _ (by assumption) (by assumption)
        | exact no _ (s (by assumption)) (by assumption)
        | exact no _ (by assumption) (s (by assumption))
        | exact no _ (s (by assumption)) (s (by assumption))
    · rintro u v hu hv (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact (nb ⟨hu, hv⟩).elim
      · exact (nb ⟨hv, hu⟩).elim
  exact na (hm.2 hD le (show D.Adj x y from Or.inr (Or.inl ⟨rfl, rfl⟩)))

private def wt (b W i : ℕ) : ℕ := if i < b then W else 1

private noncomputable def gk (b W : ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) (v : Fin k) : ℕ :=
  open Classical in ∑ y : Fin k, if H.Adj v y then wt b W y.val else 0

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

private def Cov (b B : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => Gd b B F D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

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

private theorem ordered_code {b k p : ℕ} (P : SimpleGraph (Fin k)) (S : Finset (Fin k))
    (prev : ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      ∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) :
    ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      (∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧
      ∀ i j : Fin k, i < j → (i.val < b ↔ j.val < b) →
        (∀ c < k, edgeBit p i.val c = edgeBit p j.val c) → e.symm j ∈ S → e.symm i ∈ S := by
  classical
  let cost (e : Fin k ≃ Fin k) := ∑ x ∈ S, (e x).val
  let admissible (m : ℕ) := ∃ e : Fin k ≃ Fin k, ((∀ x, (e x).val < b ↔ x.val < b) ∧
    ∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧ cost e = m
  have existsCost : ∃ m, admissible m := by
    obtain ⟨e, code⟩ := prev
    exact ⟨cost e, e, code, rfl⟩
  obtain ⟨e, ⟨base, code⟩, optimal⟩ := Nat.find_spec existsCost
  refine ⟨e, base, code, fun i j lt cls twins hj => ?_⟩
  by_contra hi
  let sw := Equiv.swap i j
  have preserves (a c : Fin k) : edgeBit p (sw a).val c.val = edgeBit p a.val c.val := by
    by_cases ha : a = i
    · subst a
      simpa [sw] using (twins c.val c.isLt).symm
    by_cases hb : a = j
    · subst a
      simpa [sw] using twins c.val c.isLt
    rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne ha hb]
  have swb (a : Fin k) : (sw a).val < b ↔ a.val < b := by
    by_cases ha : a = i
    · subst a
      simpa [sw] using cls.symm
    by_cases hb : a = j
    · subst a
      simpa [sw] using cls
    rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne ha hb]
  let new := e.trans sw
  have newCode (x y : Fin k) : P.Adj x y ↔ edgeBit p (new x).val (new y).val = true := by
    change P.Adj x y ↔ edgeBit p (sw (e x)).val (sw (e y)).val = true
    rw [preserves, edgeBit_symm p (e x).val (sw (e y)).val, preserves, edgeBit_symm]
    exact code x y
  have unchanged : ∑ x ∈ S.erase (e.symm j), (new x).val =
      ∑ x ∈ S.erase (e.symm j), (e x).val := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hnj, hxS⟩ := Finset.mem_erase.mp hx
    have hxi : e x ≠ i := fun he => hi (e.eq_symm_apply.mpr he ▸ hxS)
    have hxj : e x ≠ j := fun he => hnj (e.eq_symm_apply.mpr he)
    exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hxi hxj)
  have oldCost := Finset.sum_erase_add S (fun x => (e x).val) hj
  have newCost := Finset.sum_erase_add S (fun x => (new x).val) hj
  have oldAt : e (e.symm j) = j := e.apply_symm_apply j
  have newAt : new (e.symm j) = i := by
    change sw (e (e.symm j)) = i
    simp [sw]
  rw [oldAt] at oldCost
  rw [newAt, unchanged] at newCost
  have lower := Nat.find_min' existsCost (show admissible (cost new) from
    ⟨new, ⟨fun x => (swb (e x)).trans (base x), newCode⟩, rfl⟩)
  have lt' : i.val < j.val := lt
  dsimp [cost] at optimal lower
  omega

private theorem step {b B W k : ℕ} {F : List (ℕ × ℕ)} {A A' : List ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (cov : Cov b B F k A) (hs : ∀ p ∈ A, St b W F k A' p) : Cov b B F (k + 1) A' := by
  classical
  intro H hm
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun v : Fin (k + 1) => b ≤ v.val) (gk b W H) ⟨Fin.last k, by simp [hb]⟩
  replace hv0 : b ≤ v0.val := (Finset.mem_filter.mp hv0).2
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) v0
  have σσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ x
  have fix : ∀ x : Fin (k + 1), x.val < b → σ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h, Fin.val_last] at hx; omega)
      (fun h => by rw [h] at hx; omega)
  have σb : ∀ x : Fin (k + 1), (σ x).val < b ↔ x.val < b := fun x =>
    ⟨fun h => by have := fix _ h; rw [σσ] at this; rwa [← this] at h, fun h => by rwa [fix x h]⟩
  let H' := H.comap σ
  have adj' : ∀ x y, H'.Adj x y ↔ H.Adj (σ x) (σ y) := fun _ _ => Iff.rfl
  have hm' : Maximal (fun D : SimpleGraph (Fin (k + 1)) => Gd b B F D) H' := by
    refine ⟨hm.1.permute σ fix, fun D hD hle => ?_⟩
    have h1 : H ≤ D.comap σ := fun x y h => hle (show H.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
    have h2 := hm.2 (Gd.permute hD σ fix) h1
    intro x y h
    exact h2 (show D.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
  have wσ : ∀ x : Fin (k + 1), wt b W (σ x).val = wt b W x.val := fun x => by
    unfold wt
    by_cases h : x.val < b
    · rw [if_pos h, if_pos ((σb x).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((σb x).mp hh))]
  have key : ∀ v, gk b W H' v = gk b W H (σ v) := fun v => by
    unfold gk
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun y _ => by rw [adj', wσ, σσ]
  have hmin' : ∀ u : Fin (k + 1), b ≤ u.val → gk b W H' (Fin.last k) ≤ gk b W H' u := fun u hu => by
    rw [key, key, show σ (Fin.last k) = v0 from Equiv.swap_apply_left _ _]
    refine hmin (σ u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have := σb u
    omega
  have g' := hm'.1
  have hP0 : Gd b B F (H'.comap Fin.castSucc) :=
    { tri := fun x y z a c d => g'.tri _ _ _ a c d
      av := fun c hc ⟨f, hf⟩ => g'.av c hc
        ⟨f.trans Fin.castSuccEmb, fun i j ne hb a => hf i j ne hb a⟩
      bs := fun x y hx hy => g'.bs x.castSucc y.castSucc hx hy }
  obtain ⟨P, leP, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin k) | Gd b B F D}).exists_le_maximal hP0
  obtain ⟨p, hp, lab⟩ := cov P hP
  let S : Finset (Fin k) := Finset.univ.filter fun i => H'.Adj (Fin.last k) i.castSucc
  have memS : ∀ i, i ∈ S ↔ H'.Adj (Fin.last k) i.castSucc := fun i => by simp [S]
  obtain ⟨e, base, code, ord⟩ := ordered_code P S lab
  -- the saturated extension equals the host
  let D : SimpleGraph (Fin (k + 1)) :=
    { Adj := fun x y => H'.Adj x y ∨ ∃ i j, x = Fin.castSucc i ∧ y = Fin.castSucc j ∧ P.Adj i j ∧
        ¬ (i ∈ S ∧ j ∈ S)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨i, j, h1, h2, h3, h4⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨j, i, h2, h1, h3.symm, fun h => h4 ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨i, j, h1, h2, h3, _⟩
        · exact H'.loopless.irrefl x h
        · exact h3.ne (Fin.castSucc_injective _ (h1.symm.trans h2))⟩ }
  have dl : ∀ i, D.Adj (Fin.last k) (Fin.castSucc i) ↔ i ∈ S := fun i => by
    rw [memS]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨a, _, h1, _⟩)
    · exact h
    · exact ((Fin.castSucc_lt_last a).ne h1.symm).elim
  have dd : ∀ i j, D.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ P.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S) := by
    intro i j
    constructor
    · rintro (h | ⟨a, c, h1, h2, h3, h4⟩)
      · refine ⟨leP h, fun hh => ?_⟩
        exact g'.tri _ _ _ ((memS i).mp hh.1) ((memS j).mp hh.2) h
      · rw [Fin.castSucc_injective _ h1, Fin.castSucc_injective _ h2]
        exact ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨i, j, rfl, rfl, h1, h2⟩
  have hD : Gd b B F D := by
    refine g'.mono (fun x y h => Or.inl h) ?_ ?_
    · have t := hP.1.tri
      intro x y z
      refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
        refine Fin.lastCases ?_ (fun l => ?_) z <;> intro h1 h2 h3
      · exact h1.ne rfl
      · exact h1.ne rfl
      · exact h2.ne rfl
      · exact ((dd _ _).mp h3).2 ⟨(dl _).mp h1, (dl _).mp h2⟩
      · exact h3.ne rfl
      · exact ((dd _ _).mp h2).2 ⟨(dl _).mp h1.symm, (dl _).mp h3⟩
      · exact ((dd _ _).mp h1).2 ⟨(dl _).mp h2.symm, (dl _).mp h3.symm⟩
      · exact t _ _ _ ((dd _ _).mp h1).1 ((dd _ _).mp h2).1 ((dd _ _).mp h3).1
    · rintro x y hx hy (h | ⟨i, j, rfl, rfl, h3, _⟩)
      · exact h
      · exact (g'.bs _ _ hx hy).mpr ((hP.1.bs i j hx hy).mp h3)
  have eqD : ∀ x y, H'.Adj x y ↔ D.Adj x y := fun x y =>
    ⟨fun h => Or.inl h, fun h => hm'.2 hD (fun x y h => Or.inl h) h⟩
  -- the neighbourhood as a number
  let s := Nat.ofBits (n := k) (fun i => decide (e.symm i ∈ S))
  have hs2 : s < 2 ^ k := Nat.ofBits_lt_two_pow _
  have bit : ∀ i : Fin k, s.testBit i.val = decide (e.symm i ∈ S) := fun i => by
    exact Nat.testBit_ofBits_lt (fun i : Fin k => decide (e.symm i ∈ S)) i.val i.isLt
  have bite : ∀ i : Fin k, s.testBit (e i).val = true ↔ i ∈ S := fun i => by rw [bit]; simp
  let g : Fin (k + 1) ≃ Fin (k + 1) :=
    finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)
  have gl : g (Fin.last k) = Fin.last k := finSuccEquivLast.injective (by simp [g])
  have gc (i : Fin k) : g i.castSucc = (e i).castSucc := finSuccEquivLast.injective (by simp [g])
  have gb : ∀ x, (g x).val < b ↔ x.val < b := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · rw [gl]
    · rw [gc]; exact base i
  have lift : ∀ x y, H'.Adj x y ↔ exb p s k (g x).val (g y).val = true := by
    intro x y
    rw [eqD]
    have nk : ∀ i : Fin k, (e i).val ≠ k := fun i => (e i).isLt.ne
    refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [exb]
    · rw [gl, gc, dl, ← bite]
      simp [exb, (nk j).symm]
    · rw [gl, gc, D.adj_comm, dl, ← bite]
      simp [exb, nk i]
    · rw [gc, gc, dd, ← bite, ← bite, code]
      by_cases hij : e i = e j
      · simp [exb, hij, edgeBit_self]
      · have : (e i).val ≠ (e j).val := fun h => hij (Fin.ext h)
        have e1 : exb p s k (e i).castSucc.val (e j).castSucc.val = (edgeBit p (e i).val (e j).val &&
            !(s.testBit (e i).val && s.testBit (e j).val)) := by
          unfold exb
          rw [Fin.val_castSucc, Fin.val_castSucc, if_neg this, if_neg (nk i), if_neg (nk j)]
        rw [e1]
        cases edgeBit p (e i).val (e j).val <;> cases s.testBit (e i).val <;>
          cases s.testBit (e j).val <;> simp
  have back : ∀ x y, H'.Adj (g.symm x) (g.symm y) ↔ exb p s k x.val y.val = true := fun x y => by
    simpa using lift (g.symm x) (g.symm y)
  have we : ∀ i : Fin k, wt b W (e i).val = wt b W i.val := fun i => by
    unfold wt
    by_cases h : i.val < b
    · rw [if_pos h, if_pos ((base i).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((base i).mp hh))]
  have key0 : gk b W H' (Fin.last k) = ky b W s.testBit k := by
    rw [ky_eq _ k (by omega) (by omega), ← Equiv.sum_comp e]
    unfold gk
    rw [Fin.sum_univ_castSucc, if_neg (H'.loopless.irrefl _), add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [we, Fin.val_castSucc]
    exact if_congr (((bite i).trans (memS i)).symm) rfl rfl
  have key1 : ∀ i : Fin k, i ∉ S → gk b W H' i.castSucc = ky b W (edgeBit p (e i).val) k := by
    intro i hi
    rw [ky_eq _ k (by omega) (by omega), ← Equiv.sum_comp e]
    unfold gk
    rw [Fin.sum_univ_castSucc, if_neg (fun h => hi ((memS i).mpr h.symm)), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [we, Fin.val_castSucc]
    refine if_congr ?_ rfl rfl
    rw [eqD, dd, code]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hh => hi hh.1⟩⟩
  refine Or.elim (hs p hp s hs2 ?_ ?_ ?_) ?_ ?_
  rotate_left 3
  · rintro ⟨c, hc, f, hf⟩
    exfalso
    refine g'.av c hc ⟨f.trans g.symm.toEmbedding, fun i j ne hbit a => ?_⟩
    have := (back (f i) (f j)).mp a
    rw [hf i j ne hbit] at this
    exact Bool.noConfusion this
  · rintro ⟨c, hc, h, hb', hh⟩
    refine ⟨c, hc, σ.trans (g.trans h), fun x => ((hb' _).trans (gb _)).trans (σb x), fun x y => ?_⟩
    have h1 : H.Adj x y ↔ H'.Adj (σ x) (σ y) := by rw [adj', σσ, σσ]
    rw [h1, lift, hh]
    simp only [Equiv.trans_apply]
  · intro i j lt hj cls tw hsj
    have h1 := ord ⟨i, lt.trans hj⟩ ⟨j, hj⟩ lt cls tw
    have h2 := bit ⟨i, lt.trans hj⟩
    have h3 := bit ⟨j, hj⟩
    simp only at h2 h3
    rw [h3, decide_eq_true_eq] at hsj
    rw [h2, decide_eq_true_eq]
    exact h1 hsj
  · intro v hbv hv hsv
    have h1 : e.symm ⟨v, hv⟩ ∉ S := by
      have := bit ⟨v, hv⟩
      simp only at this
      rw [hsv] at this
      exact of_decide_eq_false this.symm
    have h2 := key1 _ h1
    rw [Equiv.apply_symm_apply] at h2
    rw [← key0, ← h2]
    refine hmin' _ ?_
    have := base (e.symm ⟨v, hv⟩)
    rw [Equiv.apply_symm_apply] at this
    simp only [Fin.val_castSucc] at this ⊢
    omega
  · intro i j hi hj ne nb hx
    have hi' : i < k + 1 := by omega
    have hj' : j < k + 1 := by omega
    have b1 := gb (g.symm ⟨i, hi'⟩)
    have b2 := gb (g.symm ⟨j, hj'⟩)
    rw [Equiv.apply_symm_apply] at b1 b2
    obtain ⟨z, h1, h2⟩ := wit hm' (x := g.symm ⟨i, hi'⟩) (y := g.symm ⟨j, hj'⟩)
      (fun h => ne (congrArg Fin.val (g.symm.injective h)))
      (fun h => nb ⟨b1.mpr h.1, b2.mpr h.2⟩)
      (fun h => by
        have := (back ⟨i, hi'⟩ ⟨j, hj'⟩).mp h
        simp only at this
        rw [hx] at this
        exact Bool.noConfusion this)
    refine ⟨(g z).val, Nat.le_of_lt_succ (g z).isLt, ?_, ?_⟩
    · have := (lift _ _).mp h1
      rwa [Equiv.apply_symm_apply] at this
    · have := (lift _ _).mp h2
      rwa [Equiv.apply_symm_apply] at this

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
      change (cond (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)) _ 0).testBit _ = true
      rw [tri_bit lt, edgeBit_symm, h]
      change (_ ||| Nat.shiftLeft 1 (32 * i + j)).testBit _ = true
      rw [Nat.testBit_or, one_bit, one_bit]
      simp
    · rw [e, edgeBit_self] at h
      exact Bool.noConfusion h
    · refine ⟨i, hi, lorB_spec.mpr ⟨j, lt, ?_⟩⟩
      change (cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) _ 0).testBit _ = true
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
      change (cond (tb q (Nat.add (Nat.div (Nat.mul i.val (Nat.sub i.val 1)) 2) j.val)) 0 _).testBit u = true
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

private theorem cov_base (b B : ℕ) (F : List (ℕ × ℕ)) : Cov b B F b [B] := fun H hm =>
  ⟨B, by simp, Equiv.refl _, fun _ => Iff.rfl, fun x y => hm.1.bs x y x.isLt y.isLt⟩

private theorem gdQ {k c : ℕ} : (fun D : SimpleGraph (Fin k) => Gd 0 0 [(10, c)] D) = fun D =>
    (∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False) ∧ ¬ Fit (10, c) D := by
  funext D
  refine propext ⟨fun h => ⟨h.tri, h.av _ (by simp)⟩, fun h => ⟨h.1, fun q hq => ?_, fun x _ hx => absurd hx (Nat.not_lt_zero _)⟩⟩
  rw [List.mem_singleton] at hq
  subst hq
  exact h.2

private def CovQ (c k : ℕ) (A : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) =>
    (∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False) ∧ ¬ Fit (10, c) D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

private theorem covQ {k c : ℕ} {A : List ℕ} : CovQ c k A ↔ Cov 0 0 [(10, c)] k A := by
  unfold CovQ Cov
  rw [gdQ]
  constructor
  · intro h H hm
    obtain ⟨p, hp, e, he⟩ := h H hm
    exact ⟨p, hp, e, fun x => by simp, he⟩
  · intro h H hm
    obtain ⟨p, hp, e, _, he⟩ := h H hm
    exact ⟨p, hp, e, he⟩

set_option maxRecDepth 9999 in
private def TB : List ℕ := [0x7f83fc3fc7f9feffff0000000, 0x180000fff001f87e3f3f7ff8000, 0x1c001f000fc1f87e3f3f7ff8000, 0x1e000f000fc1f87e3f3f7ff8000, 0x1e00007c07df07c01f1f3effc00, 0x1f0007807800f83e1f1f3effc00, 0x18f038038000f83e1f1f3effc00, 0x180fb003001f07c01f1f3effc00, 0x1f80003c03c079e0f0f01e7bfc0, 0x1c079c01c03801e0f0f01e7bfc0, 0xc1fff000000007e3f3f7ff8000, 0x1300600087ef003fe01f3effc00, 0x13806000c3e7801ef0f01e7bfc0, 0x12386000fc207f000f0f1e7bfc0, 0x1207e000c3e78600f0f01e7bfc0, 0x1380600107df01c01f1f3effc00, 0x13c0600063f3801e0f70e07bfc0, 0x1270600107df06001f1f3effc00, 0x10f8600063f3831f8f00007bfc0, 0x11f0600087ef043e001f3effc00, 0x1c0000fdf03e007e3f3f7ff8000, 0x380700043d781e00ff01e7bfc0, 0x14c058007c33801e0f0f1e7bfc0, 0x143858007c3c001e0f0f1e7bfc0, 0x1407cc0103f801e0f0f01e7bfc0, 0x14c0580203c383e1f00f1e7bfc0, 0x11e0700031d9c670070771c1df8, 0x1438580203cc03e1f00f1e7bfc0, 0x107c700031d9c670c7c70001df8, 0x1e00007cf81f07c01f1f3effc00, 0x70066011c00781ff00f1e7bfc0, 0x6606c010e00380ec7c771c1df8, 0x6186c003c007f800f0f1e7bfc0, 0x3c066011c10781e700f1e7bfc0, 0x170047020e003bf1f8070e39df8, 0x11e040e3c006398e070771c1df8, 0x12384e021c207f000f0f1e7bfc0, 0x3807000b808f83e1fe03effc00, 0x19e030030001f87e3f3f7ff8000, 0x14305800783c003e1f1f3effc00, 0x10787000f001f87e3f3f1e78000, 0x12704c023820fe001f1f3effc00, 0x1e000f00f001f87e3f3f7ff8000, 0x70066011c03801ff00f1e7bfc0, 0x6186c003c0607800f0f1e7bfc0, 0x700660083c07b1e7070e07bfc0, 0x6606c0031c03e0e383871c1df8, 0x6186c0103c07980f0f01e7bfc0, 0x5c0780023c07ae0700fe07bfc0, 0xf00780007c0fbc1e01f3effc00, 0x103c780007c0fbc1e01f3e39c00, 0x14381e0263f0001e0f70e07bfc0, 0x1f00007c07cf03c1e01f3effc00, 0xc03cf000e260670070771c1df8, 0x4cc5e001e33000e0760c039df8, 0x5e0730041c03c70073871c1df8, 0x7c05e021c00781e0f70e07bfc0, 0xf807c0003c079e0f0f01e7bfc0, 0x18039f027031c00e073871c1df8, 0x70051826000f83fe01f3effc00, 0x53051826000fc3f801f3effc00, 0x1f0007007001f87e3f3f7ff8000, 0xe002cc0c3c079e0c0c01e7bfc0, 0xc0c398181c03b01801f3effc00, 0xa182cc0c3e07980c0c01e7bfc0, 0x70061c1600c001ff00f1e7bfc0, 0x66060e1c018000ec7c771c1df8, 0x78068c13006001e0ff01e7bfc0, 0x5c061c16020041e700f1e7bfc0, 0xf005e0003cf80e0700f1e7bfc0, 0xc706381c038003e1f1f3effc00, 0x14c019c383c38301800f1e7bfc0, 0x1c701c01c038003e1f1f3effc00, 0x1f80fc01fc3f8fe0f0f1e00000, 0xcc047c003f3831f8f00007bfc0, 0x9e04ce001de3f8e000071c1df8, 0x9980fc330187e1e00001e7bfc0, 0x4f847c203f0031f8f00007bfc0, 0x70017c0e3cc781e7000007bfc0, 0x5801bc1c3e0780000f01e7bfc0, 0x16000fc1c3d879e000001e7bfc0, 0x7f0387f87c00000001f3effc00, 0x180001ffe003f8fe7f7ffe00000, 0x10f0780007c0f83e1f1f3effc00, 0x1c001e001fc3f8fe7f7ffe00000, 0x11c070001fc3f8fe7f7ffe00000, 0xff87fc7fcffbffff000000000, 0x7801c3efc0079e000001e7bfc0, 0x7c01fc383c38000000f1e7bfc0, 0x7381fc383cc0000000f1e7bfc0, 0xe0fff80000000001f1f3effc00, 0x8604c03000a3d7047b80fc1df8, 0x184c0c03000bc50e7887c039df8, 0x18438c03000a3d7047b881c1df8, 0x5404e03000b841e700f1e7bfc0, 0x6404e03000b841e700f1e7bfc0, 0x7004e03000f801e700f1e7bfc0, 0x8c04983000bc50f1807f039df8, 0x881cb03000f841f300c1e7bfc0, 0x84c4983000bc50f1887c039df8, 0x8704e03000ec44e58270e3e1f8, 0x9604e03000dc48e38470fc1df8, 0x18818b03000f841f300c1e7bfc0, 0x184c0983000bc50f1887c039df8, 0x5804cc30007841ec00f1e7bfc0, 0x6804cc30007841ec00f1e7bfc0, 0x86048e3000dc48f80470fc1df8, 0x84c481f000c3cf18078c039df8, 0x8704963000ec44f80270e3e1f8, 0x8e048e30007c60ec0380e39df8, 0x9c04c63000bc50e6007f039df8, 0x981ccc3000f841ec00c1e7bfc0, 0x94c4c63000bc50e6087c039df8, 0x6404bc3000b841f000f1e7bfc0, 0x94c49e3000bc50f0087c039df8, 0x943c91f000a3d7100b881c1df8, 0x8b84f0300069e5813035860f1e, 0x1e00031cce1e0780070771c1df8, 0x1e00031cce183e0ec0c071c1df8, 0x1300e03800ac14e0727b03e1f8, 0x2a00e038009c10e470771c1df8, 0x18218e03800b811e0f0fe063fc0, 0x181c0e03800ac14e2727b1381f8, 0xb85302c0216026d3835860f1e, 0x2a05302c021c00ec78771c1df8, 0x2e05302c021c00ec70771c1df8, 0x6a05302c001c00ec78771c1df8, 0x901d0c23030620730cc679b31e, 0x88650c23030620733c0679b31e, 0xb8504ec0216180d3835860f1e, 0x2c05262c02038c0f8780e39df8, 0x28c5262c02038c0f8e00e39df8, 0x2e0510ec02460607333666331e, 0x3c05862602038c00778f039df8, 0x4c05262c02038c0f8780e39df8, 0x48c5262c02038c0f8e00e39df8, 0x4b050e2c0203980f8980e39df8, 0x5c05862602038c00778f039df8, 0xb01d40e3030606130cc679b31e, 0xb05302c006c63027074e3e1f8, 0xac50c2c00787800f071e3bdc0, 0x2b05302c006c43027074e3e1f8, 0x6805c02301181e00f0f1e7bfc0, 0x61850c2c00607800f0f1e7bfc0, 0x6a05302c00584600f0f1e7bfc0, 0x93050626003c3c198070e39df8, 0x14c46638003c30f0760c039df8, 0x50c58626023000e071f3effc00, 0x1f0007801e03c03e1f1f3e39c00, 0x96046320c306387033061e0cde, 0x9584782033c00e64313066331e, 0x94c46621830c30f0760c039df8, 0x7049626022c44f80270e3e1f8, 0x5c49626022c44f80270f381f8, 0x47049626020c44f80270e3e1f8, 0x4e04cc23021841ec00f1e7bfc0, 0x5804cc23021841ec00f1e7bfc0, 0x5184cc23028041ec00f1e7bfc0, 0x54049c26023841f000f1e7bfc0, 0x5c049c26023841e000f1e7bfc0, 0xa8048e23021c40ec0f80e39df8, 0x128048e23021c40ec0f80e39df8, 0x126048e26021c40f80470fc1df8, 0x1301c028626004e07d84e3e1f8, 0x14184300c3d87fe000001e7bfc0, 0x561862982c000e071f26fcc00, 0x1581982832c00260373866331e, 0x1430460181f03830181f3effc00, 0x2c14c28c26001f0fc01e3bdc0, 0x3c14628626004f27c04e381f8, 0x12c14c28c26001f07c01e3bdc0, 0x34014628623000f0760f039df8, 0xa8014c28c26001f0fc01e7bfc0, 0x186020e0ce183ff000000e39df8, 0x2581983030f02018c130698f1e, 0x2581983600360198c130698f1e, 0x18c001e1983f003018070e39df8, 0x53018636000c0c180070e39df8, 0x981703c0029826ac0c2760f1e, 0x2981703c0029806ac0c2760f1e, 0x1e00041c31d1c1f0c7f80001df8, 0x3301703c002380e98380ec1df8, 0xe002ce0ce0039f0c0c00e39df8, 0x3879c3dfc3f800000001e7bfc0, 0xa803c028000781ef0f01e7bfc0, 0x1819bc03c000781ef0f01e7b300, 0xf06260d823060e98180e39df8, 0x4cc68607823030f87000039df8, 0x4e0601cf03001f038380e39df8, 0x5e0601cf0200670070771c1df8, 0xc86640c3c21859933c0061b31e, 0x16038f03ce060180070771c1df8, 0x219c0cfc00781800f0f1e7b300, 0x2a043330c186418c3836180cde, 0x2a840cf03181c06f0a01e7b300, 0x2a8430f031e05003323610331e, 0xaa84cc003c79946c3831863300, 0x86640cfc000781ef0f0061b300, 0x10cc3801660c380e7860c039df8, 0xaa303130c198603f2b7940000, 0x2a830c1c3181806c080671b31e, 0x4a830c1c3046180f0a00618cde, 0x9983c3303001806c0c01e7bfc0, 0x8cc1e1e01f300301860c039df8, 0x2161e03461300800707f038dd8, 0x3181e03581060180313d898f1e, 0x1a0c2180780c3b0ff8000039df8, 0x4981e03431200c01303d898f1e, 0x4d01e03461200c00707b039df8, 0xb81f02f02098582c0c2618f1e, 0x2a61cc2cc2219004303e60331e, 0x33017827820383187183039df8, 0x2f01d82d820383098180e39df8, 0x11e0401f0e1e078038380e39df8, 0xa0c178278203c0187183039df8, 0xa8613c23c281c01c3301860cde, 0xa1c1f02f020380038380e39df8, 0xa601f02c020387038380e39df8, 0x7e05f0201c1c07038070e39df8, 0x198013c23c281c18c33c1860cde, 0x190193c23c281c19c03c1860cde, 0x1c00061d81c3c3319860c039df8, 0x18018c3303198660c0c01e7bfc0, 0x140c061f81c303319860c039df8, 0x10198c3303d98660c0c01e7b300, 0xc0c3e01e003000e0778f039df8, 0x8cc3e038003c00e0760c039df8, 0xb003e02600380e00f0f1e7bfc0, 0xce0271d81c1c3f1f8000001df8, 0x17826c1ec3060860343066331e, 0x3982c30cf078198c0c00618cde, 0x33c67818630c30180070e39df8, 0xe3871c71c1f87e3f3871c0000, 0x1e00003cc307878033331e7b300, 0xc603f01c0003870070771c1df8, 0xf8014cc0cc07818f0c01e7b300, 0x3f81fcfc1f87e00f0f1e00000, 0x1e00031cce01f87ec7c771c0000, 0x1660401cce01f87ec7c771c0000, 0xa198c3cc31f878000001e7b300, 0xf81cc0dce5e0868c0c066001e, 0x44a21c2703001a72c135060e1e, 0xc2a623040f0009fb04c8703ec0, 0x30a21c24730019123c0461b0de, 0x32221c24730013123c0461b0de, 0x422a1c244f001a72cc05840f1c, 0x442a1c244f001a72cc05060f1c, 0x4aa26325330009fb0038703ec0, 0x42aa53250f000e78c30e60321c, 0x8c1d10e0c1a1e608c0ce06331e, 0x4a822c21b3000e78c23860031e, 0x1c0c09807038008e98380ec1df8, 0xc0ae08c703800a6ac2c276421c, 0xc0e608c703800a6ac2c276401e, 0x1c06008c703800a6ac2c276431e, 0x11306070703800a68c2c2664c1e, 0x30c02b2862c00c1e0070638dd8, 0x1c0184c083260078f0cc0618cde, 0x56601c862c00f1e0070638dd8, 0x30a01b287260211c023461c0de, 0x1248018e84e60207c02c586431e, 0x4981982b82063010c032698f1e, 0x4a62a0e90e182873080e00331e, 0x98c526201d4c40e6087c0ffc00, 0x458055203f80078c3831940cc0, 0x2a870303c181c06f0a0061b31e, 0xa604f0003de661803036183fc0, 0xa9843c080c79986cccc000331e, 0x9987c0003c19866c0c01e7b300, 0xae0730003d81c06cc0c6183fc0, 0x55025420ce061e05cac061801e, 0x1019cf0003c67f860c0c6183300, 0x530154c0e985800c0c1252680, 0xb40154c0e985800c041e11e80, 0xd08550c3281d80300039408de, 0x2a85302c001e0583323671801e, 0x29850320c1e05803c0c0618cde, 0x1c201280e030c2806007b039df8, 0x14c0950c330187820334f58000, 0x607bc30f306018003036183fc0, 0x33015580ce1a18f0301842680, 0x1150854f0321918000f6181680, 0x2a0700030d86460c3831863fc0, 0x607b3c3cc000000c3c31863fc0, 0x10a870003c181e18f0a0061b31e, 0xa860c130181e18f0a0061b31e, 0xa1e00d30186660c3801863fc0, 0xaa60310c1e01863323794001e, 0x2a860c130181c18f0a0061b31e, 0x680600d031185800f0f679b300, 0x618600d03060600c3c31863fc0, 0x3a03c00b306601e30b0061bfc0, 0x5283c0083c0786680cc671b300, 0x4660f30c3d987e00000061bfc0, 0x29b80c8f01e260c0cc670001e, 0x5a0380c8f01e21880b01e78cc0, 0x1a82f008f01e666000c671801e, 0x1a62c30bc07878600301800cde, 0x5282c30b0c41e6600c0610331e, 0x1560503210c980e6334f1e03300, 0x186604ce40e7821ecfc00003300, 0x18818331832c6087b0400783fc0, 0x11e040f070f66266330c618001e, 0x107c301ff001c0703f3f0e38000, 0x4c6463210e1809e3f436780000, 0x180a030cc0ca7d664cb01983200, 0xc3981ca7eb39316018c0c6000, 0x703d8e071cfc381c0000001df8, 0x1c0510150c26060053ac2760f0c, 0x60560150c06060053ac2760f0c, 0x60c309708c6060053ac276411c, 0x1a85140a82706000c83181cf1e, 0x14c08b10b24c6004087c038dd8, 0xc2088c50b24c6004887c030998, 0x4160a512b24860048a3811c0de, 0x17000543c0019998f0a0061b31e, 0x1948058308061e1843831863fc0, 0x18180b0e330199e63cfc000001e, 0x114835030c041c18233359e001e, 0x2b803cccf01f81ec3831860000, 0x114845030307860660b0061b31e, 0x222c543800199100f0f6713300, 0x1158403f0c061e1843b319e0000, 0x15805c00fc79e7843831860000, 0x250851515207e003c8239408c0, 0x2b80bc61f039316018c044000, 0x9209054650b878012035060e1c, 0xa18481442b0520b30c02760f0c]



/-! ### Gluing: vertex 0 has exactly `j` neighbours, and the new vertex is one of them -/

private structure Gv (j : ℕ) (F : List (ℕ × ℕ)) {k : ℕ} (z : Fin k) (H : SimpleGraph (Fin k)) : Prop where
  tri : ∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → False
  av : ∀ c ∈ F, ¬ Fit c H
  nb : ∃ S : Finset (Fin k), S.card = j ∧ ∀ x, x ∈ S ↔ H.Adj z x

private theorem Gv.mono {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H D : SimpleGraph (Fin k)} (h : Gv j F z H)
    (le : H ≤ D) (t : ∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False)
    (nb : ∀ y : Fin k, D.Adj z y → H.Adj z y) : Gv j F z D where
  tri := t
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f, fun i j ne hb a => hf i j ne hb (le a)⟩
  nb := by
    obtain ⟨S, h1, h2⟩ := h.nb
    exact ⟨S, h1, fun x => (h2 x).trans ⟨fun a => le a, nb x⟩⟩

private theorem Gv.same {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H D : SimpleGraph (Fin k)} (h : Gv j F z H)
    (d : Gv j F z D) (le : H ≤ D) (y : Fin k) (a : D.Adj z y) : H.Adj z y := by
  obtain ⟨S, h1, h2⟩ := h.nb
  obtain ⟨T, h3, h4⟩ := d.nb
  have sub : S ⊆ T := fun x hx => (h4 x).mpr (le ((h2 x).mp hx))
  have : S = T := Finset.eq_of_subset_of_card_le sub (by omega)
  exact (h2 y).mp (this ▸ (h4 y).mpr a)

private theorem Gv.permute {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H : SimpleGraph (Fin k)} (h : Gv j F z H)
    (σ : Equiv.Perm (Fin k)) (fix : σ z = z) : Gv j F z (H.comap σ) where
  tri := fun x y z a c d => h.tri _ _ _ a c d
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
  nb := by
    obtain ⟨S, h1, h2⟩ := h.nb
    refine ⟨S.map σ.symm.toEmbedding, by rw [Finset.card_map, h1], fun x => ?_⟩
    rw [SimpleGraph.comap_adj, fix, ← h2, Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨σ x, hx, by simp⟩

/-- In a maximal graph, a non-edge away from vertex 0 has a common neighbour. -/
private theorem witv {j k : ℕ} {F : List (ℕ × ℕ)} {o : Fin k} {H : SimpleGraph (Fin k)}
    (hm : Maximal (fun D : SimpleGraph (Fin k) => Gv j F o D) H) {x y : Fin k} (ne : x ≠ y)
    (nx : x ≠ o) (ny : y ≠ o) (na : ¬ H.Adj x y) : ∃ z, H.Adj x z ∧ H.Adj y z := by
  by_contra no
  push Not at no
  let D : SimpleGraph (Fin k) :=
    { Adj := fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      symm := ⟨fun u v h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.loopless.irrefl u h
        · exact ne (h1.symm.trans h2)
        · exact ne (h2.symm.trans h1)⟩ }
  have le : H ≤ D := fun u v h => Or.inl h
  have hD : Gv j F o D := by
    refine hm.1.mono le ?_ ?_
    · have t := hm.1.tri
      have s : ∀ {u v}, H.Adj u v → H.Adj v u := fun h => h.symm
      have l : ∀ u, ¬ H.Adj u u := fun u => H.loopless.irrefl u
      intro u v w h1 h2 h3
      rcases h1 with h1 | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with h2 | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
        rcases h3 with h3 | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> subst_vars
      all_goals first
        | exact t _ _ _ h1 h2 h3
        | exact ne rfl
        | exact l _ (by assumption)
        | exact no _ (by assumption) (by assumption)
        | exact no _ (s (by assumption)) (by assumption)
        | exact no _ (by assumption) (s (by assumption))
        | exact no _ (s (by assumption)) (s (by assumption))
    · rintro v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact (nx h1.symm).elim
      · exact (ny h1.symm).elim
  exact na (hm.2 hD le (show D.Adj x y from Or.inr (Or.inl ⟨rfl, rfl⟩)))


private def CovV (j : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ (z : Fin k), z.val = 0 → ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => Gv j F z D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < 1 ↔ x.val < 1) ∧
      ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

private def StV (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    s.testBit 0 = true → (∀ u < k, edgeBit p 0 u = true → s.testBit u = false) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < 1 ↔ x.val < 1) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)

private theorem stepV {j k : ℕ} {F : List (ℕ × ℕ)} {A A' : List ℕ} (hb : 1 ≤ k)
    (cov : CovV j F k A) (hs : ∀ p ∈ A, StV F k A' p) : CovV (j + 1) F (k + 1) A' := by
  classical
  intro z hz H hm
  let o : Fin k := ⟨0, hb⟩
  have oz : o.castSucc = z := Fin.ext hz.symm
  subst oz
  obtain ⟨v0, hv0⟩ : ∃ v0, H.Adj o.castSucc v0 := by
    obtain ⟨S, h1, h2⟩ := hm.1.nb
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨x, (h2 x).mp hx⟩
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) v0
  have σσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ x
  have fixo : σ o.castSucc = o.castSucc := Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last o).ne hv0.ne
  have fix : ∀ x : Fin (k + 1), x.val < 1 → σ x = x := fun x hx => by
    have : x = o.castSucc := Fin.ext (by
      have h0 : o.castSucc.val = 0 := rfl
      omega)
    rw [this, fixo]
  have σb : ∀ x : Fin (k + 1), (σ x).val < 1 ↔ x.val < 1 := fun x =>
    ⟨fun h => by have := fix _ h; rw [σσ] at this; rwa [← this] at h, fun h => by rwa [fix x h]⟩
  let H' := H.comap σ
  have adj' : ∀ x y, H'.Adj x y ↔ H.Adj (σ x) (σ y) := fun _ _ => Iff.rfl
  have hm' : Maximal (fun D : SimpleGraph (Fin (k + 1)) => Gv (j + 1) F o.castSucc D) H' := by
    refine ⟨hm.1.permute σ fixo, fun D hD hle => ?_⟩
    have h1 : H ≤ D.comap σ := fun x y h => hle (show H.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
    have h2 := hm.2 (Gv.permute hD σ fixo) h1
    intro x y h
    exact h2 (show D.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
  have ol : H'.Adj o.castSucc (Fin.last k) := by
    rw [adj', fixo, show σ (Fin.last k) = v0 from Equiv.swap_apply_left _ _]
    exact hv0
  have g' := hm'.1
  have hP0 : Gv j F o (H'.comap Fin.castSucc) :=
    { tri := fun x y z a c d => g'.tri _ _ _ a c d
      av := fun c hc ⟨f, hf⟩ => g'.av c hc
        ⟨f.trans Fin.castSuccEmb, fun i j ne hb a => hf i j ne hb a⟩
      nb := by
        obtain ⟨S, h1, h2⟩ := g'.nb
        refine ⟨Finset.univ.filter fun x => x.castSucc ∈ S, ?_, fun x => by simp [h2]⟩
        have e : S = insert (Fin.last k) ((Finset.univ.filter fun x : Fin k => x.castSucc ∈ S).map Fin.castSuccEmb) := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [h2, ol]
          · simp [(Fin.castSucc_lt_last i).ne]
        have := congrArg Finset.card e
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at this
        omega }
  obtain ⟨P, leP, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin k) | Gv j F o D}).exists_le_maximal hP0
  have sameP : ∀ y, P.Adj o y → H'.Adj o.castSucc y.castSucc := fun y a => hP0.same hP.1 leP y a
  obtain ⟨p, hp, lab⟩ := cov o rfl P hP
  let S : Finset (Fin k) := Finset.univ.filter fun i => H'.Adj (Fin.last k) i.castSucc
  have memS : ∀ i, i ∈ S ↔ H'.Adj (Fin.last k) i.castSucc := fun i => by simp [S]
  obtain ⟨e, base, code, ord⟩ := ordered_code P S lab
  -- the saturated extension equals the host
  let D : SimpleGraph (Fin (k + 1)) :=
    { Adj := fun x y => H'.Adj x y ∨ ∃ i j, x = Fin.castSucc i ∧ y = Fin.castSucc j ∧ P.Adj i j ∧
        ¬ (i ∈ S ∧ j ∈ S)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨i, j, h1, h2, h3, h4⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨j, i, h2, h1, h3.symm, fun h => h4 ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨i, j, h1, h2, h3, _⟩
        · exact H'.loopless.irrefl x h
        · exact h3.ne (Fin.castSucc_injective _ (h1.symm.trans h2))⟩ }
  have dl : ∀ i, D.Adj (Fin.last k) (Fin.castSucc i) ↔ i ∈ S := fun i => by
    rw [memS]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨a, _, h1, _⟩)
    · exact h
    · exact ((Fin.castSucc_lt_last a).ne h1.symm).elim
  have dd : ∀ i j, D.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ P.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S) := by
    intro i j
    constructor
    · rintro (h | ⟨a, c, h1, h2, h3, h4⟩)
      · refine ⟨leP h, fun hh => ?_⟩
        exact g'.tri _ _ _ ((memS i).mp hh.1) ((memS j).mp hh.2) h
      · rw [Fin.castSucc_injective _ h1, Fin.castSucc_injective _ h2]
        exact ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨i, j, rfl, rfl, h1, h2⟩
  have hD : Gv (j + 1) F o.castSucc D := by
    refine g'.mono (fun x y h => Or.inl h) ?_ ?_
    · have t := hP.1.tri
      intro x y z
      refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
        refine Fin.lastCases ?_ (fun l => ?_) z <;> intro h1 h2 h3
      · exact h1.ne rfl
      · exact h1.ne rfl
      · exact h2.ne rfl
      · exact ((dd _ _).mp h3).2 ⟨(dl _).mp h1, (dl _).mp h2⟩
      · exact h3.ne rfl
      · exact ((dd _ _).mp h2).2 ⟨(dl _).mp h1.symm, (dl _).mp h3⟩
      · exact ((dd _ _).mp h1).2 ⟨(dl _).mp h2.symm, (dl _).mp h3.symm⟩
      · exact t _ _ _ ((dd _ _).mp h1).1 ((dd _ _).mp h2).1 ((dd _ _).mp h3).1
    · intro y
      refine Fin.lastCases (fun _ => ol) (fun i h => ?_) y
      exact sameP i ((dd _ _).mp h).1
  have eqD : ∀ x y, H'.Adj x y ↔ D.Adj x y := fun x y =>
    ⟨fun h => Or.inl h, fun h => hm'.2 hD (fun x y h => Or.inl h) h⟩
  -- the neighbourhood as a number
  let s := Nat.ofBits (n := k) (fun i => decide (e.symm i ∈ S))
  have hs2 : s < 2 ^ k := Nat.ofBits_lt_two_pow _
  have bit : ∀ i : Fin k, s.testBit i.val = decide (e.symm i ∈ S) := fun i => by
    exact Nat.testBit_ofBits_lt (fun i : Fin k => decide (e.symm i ∈ S)) i.val i.isLt
  have bite : ∀ i : Fin k, s.testBit (e i).val = true ↔ i ∈ S := fun i => by rw [bit]; simp
  let g : Fin (k + 1) ≃ Fin (k + 1) :=
    finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)
  have gl : g (Fin.last k) = Fin.last k := finSuccEquivLast.injective (by simp [g])
  have gc (i : Fin k) : g i.castSucc = (e i).castSucc := finSuccEquivLast.injective (by simp [g])
  have gb : ∀ x, (g x).val < 1 ↔ x.val < 1 := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · rw [gl]
    · rw [gc]; exact base i
  have lift : ∀ x y, H'.Adj x y ↔ exb p s k (g x).val (g y).val = true := by
    intro x y
    rw [eqD]
    have nk : ∀ i : Fin k, (e i).val ≠ k := fun i => (e i).isLt.ne
    refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [exb]
    · rw [gl, gc, dl, ← bite]
      simp [exb, (nk j).symm]
    · rw [gl, gc, D.adj_comm, dl, ← bite]
      simp [exb, nk i]
    · rw [gc, gc, dd, ← bite, ← bite, code]
      by_cases hij : e i = e j
      · simp [exb, hij, edgeBit_self]
      · have : (e i).val ≠ (e j).val := fun h => hij (Fin.ext h)
        have e1 : exb p s k (e i).castSucc.val (e j).castSucc.val = (edgeBit p (e i).val (e j).val &&
            !(s.testBit (e i).val && s.testBit (e j).val)) := by
          unfold exb
          rw [Fin.val_castSucc, Fin.val_castSucc, if_neg this, if_neg (nk i), if_neg (nk j)]
        rw [e1]
        cases edgeBit p (e i).val (e j).val <;> cases s.testBit (e i).val <;>
          cases s.testBit (e j).val <;> simp
  have back : ∀ x y, H'.Adj (g.symm x) (g.symm y) ↔ exb p s k x.val y.val = true := fun x y => by
    simpa using lift (g.symm x) (g.symm y)
  have eo : (e o).val = 0 := by have := (base o).mpr (show o.val < 1 by simp [o]); omega
  refine Or.elim (hs p hp s hs2 ?_ ?_ ?_ ?_) ?_ ?_
  rotate_left 4
  · rintro ⟨c, hc, f, hf⟩
    exfalso
    refine g'.av c hc ⟨f.trans g.symm.toEmbedding, fun i j ne hbit a => ?_⟩
    have := (back (f i) (f j)).mp a
    rw [hf i j ne hbit] at this
    exact Bool.noConfusion this
  · rintro ⟨c, hc, h, hb', hh⟩
    refine ⟨c, hc, σ.trans (g.trans h), fun x => ((hb' _).trans (gb _)).trans (σb x), fun x y => ?_⟩
    have h1 : H.Adj x y ↔ H'.Adj (σ x) (σ y) := by rw [adj', σσ, σσ]
    rw [h1, lift, hh]
    simp only [Equiv.trans_apply]
  · intro i j lt hj cls tw hsj
    have h1 := ord ⟨i, lt.trans hj⟩ ⟨j, hj⟩ lt cls tw
    have h2 := bit ⟨i, lt.trans hj⟩
    have h3 := bit ⟨j, hj⟩
    simp only at h2 h3
    rw [h3, decide_eq_true_eq] at hsj
    rw [h2, decide_eq_true_eq]
    exact h1 hsj
  · have := (bite o).mpr ((memS o).mpr ol.symm)
    rwa [eo] at this
  · intro u hu a
    by_contra hh
    rw [Bool.not_eq_false] at hh
    have h1 : P.Adj o (e.symm ⟨u, hu⟩) := (code _ _).mpr (by rw [Equiv.apply_symm_apply, eo]; exact a)
    have h2 : e.symm ⟨u, hu⟩ ∈ S := (bite _).mp (by rw [Equiv.apply_symm_apply]; exact hh)
    exact g'.tri _ _ _ ol (sameP _ h1) ((memS _).mp h2)
  · intro i j hi hj ne ni nj hx
    have hi' : i < k + 1 := by omega
    have hj' : j < k + 1 := by omega
    have go : ∀ (i : ℕ) (hi' : i < k + 1), i ≠ 0 → g.symm ⟨i, hi'⟩ ≠ o.castSucc := fun i hi' ni h => by
      have b1 := (gb (g.symm ⟨i, hi'⟩)).mpr (by rw [h]; simp [o])
      rw [Equiv.apply_symm_apply] at b1
      simp only at b1
      omega
    obtain ⟨z, h1, h2⟩ := witv hm' (x := g.symm ⟨i, hi'⟩) (y := g.symm ⟨j, hj'⟩)
      (fun h => ne (congrArg Fin.val (g.symm.injective h))) (go i hi' ni) (go j hj' nj)
      (fun h => by
        have := (back ⟨i, hi'⟩ ⟨j, hj'⟩).mp h
        simp only at this
        rw [hx] at this
        exact Bool.noConfusion this)
    refine ⟨(g z).val, Nat.le_of_lt_succ (g z).isLt, ?_, ?_⟩
    · have := (lift _ _).mp h1
      rwa [Equiv.apply_symm_apply] at this
    · have := (lift _ _).mp h2
      rwa [Equiv.apply_symm_apply] at this
private noncomputable def pMv (k m : ℕ) (X Y : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 4) (fun a => fc (Nat.mod (Nat.div t 4) 32) (fun i => fc (Nat.div (Nat.div t 4) 32) (fun j =>
    cond (Nat.ble (Nat.succ i) k)
      (cond (Nat.beq a 0)
        (cond (and (Nat.ble (Nat.succ j) k) (and (not (Nat.beq i j))
            (and (and (Nat.ble 1 i) (Nat.ble 1 j))
              (not (tb m (Nat.add (Nat.mul 32 i) j))))))
          (Nat.land (g0 X i) (sel X (Nat.land (rr m i) (rr m j)) (g0 Y j))) 0)
      (cond (Nat.beq a 1) (cond (Nat.ble 1 i) (sel Y (rr m i) (g0 Y i)) 0)
      (cond (Nat.beq a 2)
        (cond (and (Nat.ble (Nat.succ (Nat.succ i)) k) (and (Nat.ble 1 i)
            (Nat.beq (rr m i) (rr m (Nat.succ i)))))
          (Nat.land (g0 X (Nat.succ i)) (g0 Y i)) 0)
        (cond (Nat.beq i 0) (g0 Y 0) (cond (tb m i) (g0 X i) 0)))) ) 0)))

private theorem pMv_sound {k p s t : ℕ} (hk : k ≤ 31)
    (h : (pMv k (mat k p) ((List.range k).map (fX k)) ((List.range k).map (fY k)) t).testBit s = true)
    (ord : ∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true)
    (z0 : s.testBit 0 = true) (zu : ∀ u < k, edgeBit p 0 u = true → s.testBit u = false)
    (mx : ∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) : False := by
  unfold pMv at h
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
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true c3.1; omega
    have nj : j ≠ 0 := by have := Nat.le_of_ble_eq_true c3.2; omega
    have no : edgeBit p i j = false := by
      rw [← mat_bit hi hj (by omega), ← tb_eq]; exact c4
    obtain ⟨h1, h2⟩ := landb h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h2
    have si := xx h1
    have sj := yy h3
    obtain ⟨c, hc, e1, e2⟩ := mx i j hi.le hj.le ne ni nj (by rw [old hi hj, no]; rfl)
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
    obtain ⟨ci, h⟩ := condb h
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true ci; omega
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h
    obtain ⟨c, hc, e1, e2⟩ := mx i k hi.le le_rfl hi.ne ni (by omega) (by rw [new hi]; exact yy h3)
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
    have nb : 1 ≤ i := Nat.le_of_ble_eq_true c2
    have eq := Nat.eq_of_beq_eq_true c3
    obtain ⟨u, v⟩ := landb h
    have := ord i (i + 1) (by omega) hj (by omega) (fun c hc => by
      rw [← rr_bit hi hc (by omega), ← rr_bit hj hc (by omega), eq]) (xx u)
    rw [yy v] at this
    exact Bool.noConfusion this
  | false =>
  rw [h2, cond_false] at h
  cases h3 : Nat.beq i 0 with
  | true =>
    rw [h3, cond_true] at h
    rw [yy h] at z0
    exact Bool.noConfusion z0
  | false =>
  rw [h3, cond_false] at h
  obtain ⟨c, h⟩ := condb h
  have e : edgeBit p 0 i = true := by
    rw [← mat_bit (by omega) hi (by omega), Nat.mul_zero, Nat.zero_add, ← tb_eq]; exact c
  have h6 := xx h
  rw [zu i hi e] at h6
  exact Bool.noConfusion h6

private noncomputable def oneV (k : ℕ) (F : List (ℕ × ℕ)) (A : List ℕ) (len : ℕ) (X Y : List ℕ)
    (U : ℕ) (d : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  fc (mat k d.1) (fun m => Nat.beq (Nat.lor (lorL (pE F k m X Y U) d.2.1)
    (Nat.lor (lorL (pMv k m X Y) d.2.2.1) (lorL (pI 1 k m A len) d.2.2.2))) U)

private noncomputable def batV (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) : Bool :=
  mk (fX k) k (fun X => mk (fY k) k (fun Y => fc (full k) (fun U => fc A.length (fun len =>
    List.rec (motive := fun _ => Bool) true (fun d _ ih => and (oneV k F A len X Y U d) ih) ds))))

private theorem batV_ok {k : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hk : k ≤ 31)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) (h : batV F k A ds = true) :
    ∀ p ∈ ds.map (fun d => d.1), StV F k A p := by
  unfold batV at h
  rw [mk_eq, mk_eq, fc_eq, fc_eq] at h
  induction ds with
  | nil => intro p hp; simp at hp
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    intro p hp
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro s hs ord z0 zu mx
      unfold oneV at h1
      rw [fc_eq] at h1
      have hU := congrArg (fun x => x.testBit s) (Nat.eq_of_beq_eq_true h1)
      rw [full_bit, decide_eq_true hs] at hU
      rcases lorb hU with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inl (pE_sound hk h)
      rcases lorb h with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact (pMv_sound hk h ord z0 zu mx).elim
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inr (pI_sound hk h)
    · exact ih h2 p hp

private theorem stV_append {k : ℕ} {F : List (ℕ × ℕ)} {A l m : List ℕ} (h : ∀ p ∈ l, StV F k A p)
    (g : ∀ p ∈ m, StV F k A p) : ∀ p ∈ l ++ m, StV F k A p := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

/-! ### Start of the gluing: vertex 0 is isolated -/

private theorem isoFit {m T : ℕ} (iso : ∀ i < 10, edgeBit T 10 i = false) {D : SimpleGraph (Fin (m + 1))}
    (hz : ∀ y, ¬ D.Adj 0 y) (h : Fit (11, T) D) : Fit (10, T) (D.comap Fin.succ) := by
  obtain ⟨f, hf⟩ := h
  change Fin 11 ↪ Fin (m + 1) at f
  change ∀ i j : Fin 11, i ≠ j → edgeBit T i.val j.val = false → ¬ D.Adj (f i) (f j) at hf
  have far : ∀ j : Fin 11, ¬ D.Adj (f 10) (f j) := fun j a => by
    by_cases e : j = 10
    · rw [e] at a; exact D.loopless.irrefl _ a
    · exact hf 10 j (Ne.symm e) (iso j.val (by omega)) a
  obtain ⟨g, g0, hg⟩ : ∃ g : Fin 11 ↪ Fin (m + 1), (∀ i, i ≠ 10 → g i ≠ 0) ∧
      ∀ i j : Fin 11, i ≠ j → edgeBit T i.val j.val = false → ¬ D.Adj (g i) (g j) := by
    by_cases ex : ∃ x, f x = 0
    · obtain ⟨x, hx⟩ := ex
      refine ⟨(Equiv.swap x 10).toEmbedding.trans f, fun i hi h => ?_, fun i j ne hb a => ?_⟩
      · have h1 : Equiv.swap x 10 i = x := f.injective (h.trans hx.symm)
        have h2 : i = 10 := by
          have := congrArg (Equiv.swap x 10) h1
          simpa using this
        exact hi h2
      · change D.Adj (f (Equiv.swap x 10 i)) (f (Equiv.swap x 10 j)) at a
        by_cases i1 : i = x
        · rw [i1, Equiv.swap_apply_left] at a; exact far _ a
        by_cases i2 : i = 10
        · rw [i2, Equiv.swap_apply_right, hx] at a; exact hz _ a
        by_cases j1 : j = x
        · rw [j1, Equiv.swap_apply_left] at a; exact far _ a.symm
        by_cases j2 : j = 10
        · rw [j2, Equiv.swap_apply_right, hx] at a; exact hz _ a.symm
        rw [Equiv.swap_apply_of_ne_of_ne i1 i2, Equiv.swap_apply_of_ne_of_ne j1 j2] at a
        exact hf i j ne hb a
    · exact ⟨f, fun i _ h => ex ⟨i, h⟩, hf⟩
  have n10 : ∀ i : Fin 10, i.castSucc ≠ (10 : Fin 11) := fun i => (Fin.castSucc_lt_last i).ne
  refine ⟨⟨fun i => (g i.castSucc).pred (g0 _ (n10 i)), fun i j h => ?_⟩, fun i j ne hb a => ?_⟩
  · exact Fin.castSucc_injective _ (g.injective (Fin.pred_inj.mp h))
  · change D.Adj (Fin.succ (Fin.pred (g i.castSucc) (g0 _ (n10 i)))) (Fin.succ (Fin.pred (g j.castSucc) (g0 _ (n10 j)))) at a
    rw [Fin.succ_pred, Fin.succ_pred] at a
    exact hg i.castSucc j.castSucc (fun h => ne (Fin.castSucc_injective _ h)) hb a

private theorem startV {m T : ℕ} {A A' : List ℕ} (iso : ∀ i < 10, edgeBit T 10 i = false)
    (cov : Cov 0 0 [(10, T)] m A)
    (sh : ∀ c ∈ A, ∃ c' ∈ A', (∀ x < m + 1, edgeBit c' 0 x = false) ∧
      ∀ x < m, ∀ y < m, edgeBit c' (x + 1) (y + 1) = edgeBit c x y) : CovV 0 [(11, T)] (m + 1) A' := by
  classical
  intro z hz H hm
  have z0 : z = 0 := Fin.ext hz
  subst z0
  have no : ∀ y, ¬ H.Adj 0 y := fun y a => by
    obtain ⟨S, h1, h2⟩ := hm.1.nb
    rw [Finset.card_eq_zero] at h1
    have := (h2 y).mpr a
    rw [h1] at this
    simp at this
  have hK0 : Gd 0 0 [(10, T)] (H.comap Fin.succ) :=
    { tri := fun x y z a c d => hm.1.tri _ _ _ a c d
      av := fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        rintro ⟨f, hf⟩
        change Fin 10 ↪ Fin m at f
        change ∀ i j : Fin 10, i ≠ j → edgeBit T i.val j.val = false → ¬ H.Adj (f i).succ (f j).succ at hf
        refine hm.1.av (11, T) (by simp) ⟨⟨Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0, ?_⟩, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> intro h
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact ((Fin.succ_ne_zero _) h.symm).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact ((Fin.succ_ne_zero _) h).elim
          · simp only [Fin.snoc_castSucc] at h
            rw [f.injective (Fin.succ_injective _ h)]
        · intro i j
          change i ≠ j → edgeBit T i.val j.val = false → ¬ H.Adj
            (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0 i)
            (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0 j)
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> intro ne hb
          · exact (ne rfl).elim
          · rw [Fin.snoc_last]; exact no _
          · rw [Fin.snoc_last]; exact fun a => no _ a.symm
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hf i j (fun h => ne (congrArg _ h)) hb
      bs := fun x y hx => absurd hx (Nat.not_lt_zero _) }
  obtain ⟨K, leK, hK⟩ := (Set.toFinite {D : SimpleGraph (Fin m) | Gd 0 0 [(10, T)] D}).exists_le_maximal hK0
  let D : SimpleGraph (Fin (m + 1)) :=
    { Adj := fun x y => ∃ u v, Fin.succ u = x ∧ Fin.succ v = y ∧ K.Adj u v
      symm := ⟨fun x y ⟨u, v, h1, h2, h⟩ => ⟨v, u, h2, h1, h.symm⟩⟩
      loopless := ⟨fun x ⟨u, v, h1, h2, h⟩ => h.ne (Fin.succ_injective _ (h1.trans h2.symm))⟩ }
  have ds : ∀ x y : Fin m, D.Adj x.succ y.succ ↔ K.Adj x y := fun x y => by
    constructor
    · rintro ⟨u, v, h1, h2, h⟩
      rw [← Fin.succ_injective _ h1, ← Fin.succ_injective _ h2]
      exact h
    · exact fun h => ⟨x, y, rfl, rfl, h⟩
  have dz : ∀ y, ¬ D.Adj 0 y := fun y ⟨u, _, h, _, _⟩ => Fin.succ_ne_zero _ h
  have le : H ≤ D := fun x y a => by
    revert a
    refine Fin.cases (fun a => (no _ a).elim) (fun x => ?_) x
    refine Fin.cases (fun a => (no _ a.symm).elim) (fun y a => ?_) y
    exact (ds x y).mpr (leK a)
  have hD : Gv 0 [(11, T)] 0 D :=
    { tri := fun x y z => by
        refine Fin.cases (fun a => (dz _ a).elim) (fun x => ?_) x
        refine Fin.cases (fun a => (dz _ a.symm).elim) (fun y => ?_) y
        refine Fin.cases (fun _ a => (dz _ a.symm).elim) (fun z a c d => ?_) z
        exact hK.1.tri _ _ _ ((ds _ _).mp a) ((ds _ _).mp c) ((ds _ _).mp d)
      av := fun c hc h => by
        rw [List.mem_singleton] at hc
        subst hc
        have := isoFit iso dz h
        have e : D.comap Fin.succ = K := by
          ext x y
          exact ds x y
        rw [e] at this
        exact hK.1.av _ (by simp) this
      nb := ⟨∅, rfl, fun x => by simp [dz x]⟩ }
  have eq : H = D := le_antisymm le (hm.2 hD le)
  obtain ⟨p, hp, e, _, code⟩ := cov K hK
  obtain ⟨q, hq, q0, qs⟩ := sh p hp
  let g : Fin (m + 1) ≃ Fin (m + 1) :=
    (finSuccEquiv m).trans (e.optionCongr.trans (finSuccEquiv m).symm)
  have gz : g 0 = 0 := by simp [g]
  have gc (i : Fin m) : g i.succ = (e i).succ := by simp [g]
  refine ⟨q, hq, g, fun x => ?_, fun x y => ?_⟩
  · refine Fin.cases ?_ (fun x => ?_) x
    · rw [gz]
    · rw [gc]; simp
  · rw [eq]
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [gz]
      constructor
      · intro a; exact (dz _ a).elim
      · intro a
        have := q0 (g y).val (g y).isLt
        rw [Fin.val_zero, this] at a
        exact Bool.noConfusion a
    · refine Fin.cases ?_ (fun y => ?_) y
      · rw [gz]
        constructor
        · intro a; exact (dz _ a.symm).elim
        · intro a
          have := q0 (g x.succ).val (g x.succ).isLt
          rw [edgeBit_symm, Fin.val_zero, this] at a
          exact Bool.noConfusion a
      · rw [ds, code, gc, gc, Fin.val_succ, Fin.val_succ, qs _ (e x).isLt _ (e y).isLt]

private noncomputable def shOk (m : ℕ) (c : ℕ × ℕ) : Bool :=
  allB (fun x => and (not (edgeBit c.2 0 (Nat.succ x)))
    (allB (fun y => bq (edgeBit c.2 (Nat.succ x) (Nat.succ y)) (edgeBit c.1 x y)) x)) m

private theorem sh_ok {m : ℕ} (Z : List (ℕ × ℕ)) (h : ∀ c ∈ Z, shOk m c = true) :
    ∀ c ∈ Z.map Prod.fst, ∃ c' ∈ Z.map Prod.snd, (∀ x < m + 1, edgeBit c' 0 x = false) ∧
      ∀ x < m, ∀ y < m, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := by
  intro c hc
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
  refine ⟨z.2, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_, ?_⟩
  · intro x hx
    rcases x with _ | x
    · exact edgeBit_self _ _
    · have := allB_spec (h z hz) x (by omega)
      rw [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
  · have key : ∀ x < m, ∀ y < x, edgeBit z.2 (x + 1) (y + 1) = edgeBit z.1 x y := fun x hx y hy => by
      have := allB_spec (h z hz) x hx
      rw [Bool.and_eq_true] at this
      exact bq_eq (allB_spec this.2 y hy)
    intro x hx y hy
    rcases lt_trichotomy x y with lt | rfl | lt
    · rw [edgeBit_symm, edgeBit_symm z.1]; exact key y hy x lt
    · rw [edgeBit_self, edgeBit_self]
    · exact key x hx y lt

/-- When all chains are empty on 21 vertices, no vertex has degree `d`. -/
private theorem noDeg {d T : ℕ} (cov : CovV d [(11, T)] 21 []) (C : SimpleGraph (Fin 21))
    (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False) (av : ¬ Fit (11, T) C) (v : Fin 21)
    (S : Finset (Fin 21)) (hS : S.card = d) (hv : ∀ x, x ∈ S ↔ C.Adj v x) : False := by
  classical
  let σ : Equiv.Perm (Fin 21) := Equiv.swap 0 v
  have h0 : Gv d [(11, T)] (0 : Fin 21) (C.comap σ) :=
    { tri := fun x y z a c e => ht _ _ _ a c e
      av := fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        rintro ⟨f, hf⟩
        exact av ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
      nb := by
        refine ⟨S.map σ.symm.toEmbedding, by rw [Finset.card_map, hS], fun x => ?_⟩
        rw [SimpleGraph.comap_adj, show σ 0 = v from Equiv.swap_apply_left _ _, ← hv, Finset.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨σ x, hx, by simp⟩ }
  obtain ⟨P, _, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin 21) | Gv d [(11, T)] 0 D}).exists_le_maximal h0
  obtain ⟨p, hp, _⟩ := cov 0 rfl P hP
  simp at hp

private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private theorem isoT : ∀ i < 10, edgeBit 2286572151 10 i = false := by decide +kernel

set_option maxRecDepth 9999 in
private def da_15_0 : Ds := [
(0x7f83fc3fc7f9feffff0000000,[0xc223992540080],[54,50,46,42,38,34,36923,26,22,18,14,10,6,2,32799,29,57],[0x1ee6b16a4a0e629062080000000ff,0x1ec5a9283b8c520c4103400200101,0x1eb52507338a4188206b000400103,0x1e520c410394941ccd62c00600107,0x1e520c41039ac5a9283980080010f,0x1c520c4103dac5a9283980060011f,0x1cb5250733dac290620800040013f,0x1eb525076b0c520c4103800a00301,0x1ea4a0e6734a41882062c00c00303,0x1e941cc5734831040c5a800e00307,0x1ea4a0ed62cc520c4103801000701,0x1e941ccc5a8a41882073401200703,0x1e8398ae6b0831040b52401400707,0x1cd62d4941cc520c4103c01000f01,0x1ec5a928398a41882073401600f03,0x1ee6b107314831040b52401800f07,0x1cd62d4941cc520c4103c00a01f01,0x1ee6a928398a41882062c01a01f03,0x1ae62d4941cc520c4103c00203f01,0x10f7358b524e62906208001c07f00]),
(0x180000fff001f87e3f3f7ff8000,[0x20ee6ac2a01920,0x82e614e430060],[12347,42,38,34,30,26,32815,1464,1588,32823,18,14,10,6,2,45,21,32791,57,53,49],[0x1ac7b96a4a0e62906208001e03000,0x1af638a4188205a9283980040403f,0x1ee6b128398ab20c4102802004041,0x1ee6b0831040b41cc552402204043,0x1ee6b0831040b5250731402404047,0x1ee6b0831040b525073140260404f,0x1ee6b128398ab510620800280405f,0x1ee635073154920c4102c022040c1,0x1ee6b0e62916a188204a002a040c3,0x1ee6354941cc520c4102c024041c1,0x1ee6354941cc520c4102c026043c1,0x1ee63544188204a0e62ac028047c1,0x1af7316a4a0e62906208000404fc0]),
(0x1c001f000fc1f87e3f3f7ff8000,[0x20e65242c03960,0x82e694e430060],[16443,28727,1336,38,34,30,26,46,1708,1588,2,6,10,14,18,41,21,32791,49,57,53,1816],[0x1ee6b168398aa20c4102402c00841,0x16e635e941cc520c4102802802801,0x18b7b9aa4a0e62906208001a03800,0x1cf5a928398ac20c4103402204041,0x1ee6ad473148c188204a002e04043,0x1ee6ad431040c4a0e629003004047,0x1ee6ad473148c4a0620800320404f,0x1ee6ad473152820c41030034040c1,0x1ee6b166291491882041c036040c3,0x1ee6ad4941cc520c41030038041c1,0x1ee6a92c41cc520c4102c03a043c1,0x18f5b9aa4a0e62906208000c047c0]),
(0x1e000f000fc1f87e3f3f7ff8000,[0x25846844651460],[20539,24631,1208,34,30,26,46,42,18,14,10,6,2,37,692,21,1704,1816,57,53,32819,49],[0x1ee6a50c398ab20c4102803c00441,0x1ee6a92c3148b1882041c03e00443,0x1ee6a92c41cc520c4102c040004c1,0x1ee6b128398ab20c4102804200c41,0x1cb7a92c41cc520c4103402602401,0x1cc7a50d18820398a45a803202403,0x1cb7b14941cc520c4103403a02c01,0x1cd7b16a4a0e62906208001603c00,0x1cf59cc55250c20c4103402404041,0x1cf618a44a0ed188205a803004043,0x1ee6ad4941ccc2906208004404047,0x1cf61cc54a16a20c41034038040c1,0x1ee698a462d491882041c046040c3,0x1ee6a92861cc520c4102c048041c1,0x1cf6b16a4a0e629062080012043c0]),
(0x1e00007c07df07c01f1f3effc00,[0x1cc54a02d03980,0x82020ccb2b940],[20539,28727,50,1456,42,34,30,26,22,1208,45,14,10,6,2,53,1704,37,17,57,32787,1812,1792],[0x1ee4a1ac398a458c4102804a00421,0x1cf41d6c18820698a452403e00423,0x1ee525ac3148838c4102c04c00461,0x1ee6b1281882051cc522c04a01021,0x1ee6b14918820598a441c04c01023,0x1cf5b1073148a48c4103403e01061,0x1ee6b16a398a448c4102004e01421,0x16e6bd4920c41020e62b003a01c01,0x16e525af41cc56106208003a03420,0x1ee6b16a4a0e62906208005003c00,0x18f5a9cd20c410250731400e0401f,0x1cf5a928398a468c4103002a04021,0x1cf41d4918820698a462c03604023,0x1cf41d49188206b16629004604027,0x1ee5a928398a46b0620800520402f,0x1cf525073148c58c4103403604061,0x1ee6b16a290694082039805404063,0x1cf5250762cc520c41034046040e1,0x1ee4a16a60c4101cc5234052041e1,0x18f7356a4a0e62906208000e043e0]),
(0x1f0007807800f83e1f1f3effc00,[0x2d4941da663ca0,0x18a752c0873120,0x292b315a8600e0,0x300d10d4f48480],[24635,24631,50,1456,42,38,2,6,10,14,30,26,22,45,568,53,33,32803,1812,57,17,1704,1792],[0x1ee525076b0c520c4102c056002e1,0x16e525a8398a460c4103c05600621,0x1ee6b168398a450c4102405801621,0x1af5b8e62a9286106208004801e20,0x1ae4a16a79cc520c4103005203201,0x1af5250770c41018a462c04603203,0x1ee5a9a941cc520c4103005a03601,0x1ee6b16a4a0e62906208005c03e00,0x1ee5a9283b4c520c4103005e040e1,0x16f525cd620e629062080014041e0]),
(0x18f038038000f83e1f1f3effc00,[0x20e5599aa63d20,0x20c75a9af61520,0x25846844651460,0x20e55a9896bcc0],[20535,50,28731,1072,30,26,22,42,38,14,10,6,2,33,568,1828,32815,45,57,53],[0x1ee5a9283b4c520c41030060030e1,0x1ac7b96a4a0e62906208005c031e0,0x16f525cd620e62906208001804e00]),
(0x180fb003001f07c01f1f3effc00,[0x8830816d7a980,0x8816b16550c00,0xc416b16f50080],[16439,50,28691,14,10,6,2,42,32815,1200,34,30,26,17,22,1464],[0x1ac7b96a4a0e6290620800500301f]),
(0x1f80003c03c079e0f0f01e7bfc0,[0x358b3994543c80,0x292810da15bc00,0x25846844651460],[24631,50,46,24619,38,34,26,22,18,32799,41,10,6,2,53,1324,32783,952,28731,29,13,1808,1792],[0x18e5a9e941c62080c523405e00f01,0x18e4a0eb53cc52346208005e03910,0x1ee6b16a4a0e62906208006203f00]),
(0x1c079c01c03801e0f0f01e7bfc0,[0x358b31c6403ca0,0x8286ad2c50c00,0x4625216f68120],[20535,50,46,24591,10,6,2,38,34,26,22,18,32799,29,13,32811,53,432,57],[0x1ee6b16a4a0e6290620800640380f]),
(0xc1fff000000007e3f3f7ff8000,[0x146d588817b000,0xa463c436ac20,0x25846844651460],[12339,46,28695,18,14,10,6,2,38,34,30,26,1324,32823,21],[]),
(0x1300600087ef003fe01f3effc00,[0x86d584897b800,0xd2b1048e7b400,0x611112f5b5c0,0x25073088128c00],[16443,16439,28719,1076,30,26,22,14,10,6,2,568,564,1592,28711,17],[]),
(0x13806000c3e7801ef0f01e7bfc0,[0x9030052e7b560,0xc41401cd7ad20,0x6d0892442dc0],[16439,20539,28719,948,26,22,18,34,10,6,2,436,1312,440,28711,13],[0x18e7a96d4a062080e629004a0600f]),
(0x12386000fc207f000f0f1e7bfc0,[0x14864a1af51d60,0x20e9299c47ada0,0x10a641d4b7b520,0x148d5a14701920,0x2567315cd43c80],[16439,24635,24619,1208,34,30,22,18,10,6,2,436,1456,37,1576,25,57,28699],[]),
(0x1207e000c3e78600f0f01e7bfc0,[0x8035a5af52020,0x9230050a7ada0,0x8604a14b7b420,0x40d58d4920900],[16439,20523,28731,1208,34,1576,1456,948,26,22,18,37,10,6,2,13,57,28687],[0x1286b1ee5a862080e62900520240f]),
(0x1380600107df01c01f1f3effc00,[0xc44005ca7ada0,0xd4b1048e7b400,0x25073088128c00,0x44a72da078c80],[16439,20539,24619,952,26,22,34,1192,14,10,6,2,568,948,49],[]),
(0x13c0600063f3801e0f70e07bfc0,[0x868081677b9a0,0x4141dcd7ac60,0x4081896f3b9a0,0x21a71892b50020,0x292d614e443cc0],[16439,24635,24611,30,1308,38,22,18,820,1456,33,10,6,2,1592,13,28687,1808],[]),
(0x1270600107df06001f1f3effc00,[0x106e689617a800,0x86d5848a7b800,0x88b039437b420,0x28e26b92122c00],[16439,20523,24635,1208,34,1448,1580,564,41,14,10,6,2,37,32799],[]),
(0x10f8600063f3831f8f00007bfc0,[0x44301dc87ada0,0x20ed188a123c00,0x413a06472da0,0xc4b6a1c0784e0],[16439,20515,30,28731,796,22,18,38,10,6,2,28687,32811,13,41],[]),
(0x11f0600087ef043e001f3effc00,[0xc8e484407b560,0xc4b081247b5c0,0x82972da329000,0x80468d61725e0],[16439,16423,28731,1336,1444,1580,564,14,10,6,2,49,32803,30,17,26,22],[]),
(0x1c0000fdf03e007e3f3f7ff8000,[0x148c0046b7b840,0x462601c431560,0x100e60ca27ac20],[16443,28723,46,1708,696,18,14,10,6,2,36907,38,34,53,30,21,26],[]),
(0x380700043d781e00ff01e7bfc0,[0xc48701417ada0,0x46e501a27a160,0x8607054442da0,0xd600894d43dc0],[16443,16439,28723,1076,1184,1464,26,22,18,10,6,2,13,440,1576,32799,37,1720],[0x18f7356a4a0e62906208004e0600f]),
(0x14c058007c33801e0f0f1e7bfc0,[0x194541dcd7a480,0x19282154d7b8e0,0x1506511ae79d20,0x188e425a501d40],[20539,20535,28723,820,22,18,38,30,10,6,2,25,1068,1436,32783,1572,57,1328,33,824,41],[0x18f7356a4a0e62906208004c06070]),
(0x143858007c3c001e0f0f1e7bfc0,[0x1486521af59d20,0x2147315cd7a480,0x18a441d697b540,0x14c43a1a95bd40,0x20ea691c6480a0,0x18a4521676bd20],[20535,24635,24623,1080,30,38,22,18,10,6,2,1328,1572,41,812,25,57,436,1424,1580,1820,53,33],[0x1ee6b1662a92820c4101c066020b1]),
(0x1407cc0103f801e0f0f01e7bfc0,[0xc22501687b520,0x9430810b7a5a0,0x869585487b400,0xc4a081a87ad20,0x82050d6923500],[20535,20527,28731,1336,1580,1200,34,26,22,18,10,6,2,13,948,37,428,1832,53],[0x128735ec5a8e62906208005a0280f]),
(0x14c0580203c383e1f00f1e7bfc0,[0x86a005697b5c0,0xd4202dcd7a420,0x462525ae7ac00,0x25846844651460],[20539,20535,24623,824,22,18,38,2,6,10,28687,1572,1324,45,41,1076,57,13,820],[]),
(0x11e0700031d9c670070771c1df8,[0x562019cd7a8e0,0x18ed5852243c00,0x25a8214ec33c60,0x250d614e433c60,0x413994872da0],[20535,24635,24607,26,1176,34,42,2,6,312,18,14,29,692,28719,1456,9],[]),
(0x1438580203cc03e1f00f1e7bfc0,[0x943005cd7a560,0x86b705a978140,0xd4b0812d7b840,0x44048dae7ad40,0x25846844651460],[20535,20527,24635,1080,30,38,1324,22,18,10,6,2,1572,436,13,32795,57],[]),
(0x107c700031d9c670c7c70001df8,[0x96131dcd7a800,0x8eb080ce7b540,0x15a3224ec33d00,0x1da6080aa20c40,0xca44a0ec335e0],[20535,20511,26,28731,664,18,14,42,34,6,2,312,29,1576,28719,1204,9,57,308,1824],[]),
(0x1e00007cf81f07c01f1f3effc00,[0x11830096e7a820,0x4625a9cc78080,0x8118965629c0],[20539,28727,568,14,10,6,2,46,42,28723,1704,53,36903,34,30,26,17,22],[0x1cf6b16a4a0e62906208000e0401f]),
(0x70066011c00781ff00f1e7bfc0,[0x190a7116d79ca0,0x18886956f3a9c0,0x10ae599a702900,0x20eb215867b940,0x148a3a1ab7b8c0],[16443,20535,24627,1332,1192,1080,30,22,18,824,1196,37,49,25,28719,52,1204,41],[])]

set_option maxRecDepth 9999 in
private def da_15_1 : Ds := [
(0x6606c010e00380ec7c771c1df8,[0x10a950dc87b560,0x10aa48da87b960,0x106e595a802920,0x2568291ee62860,0xcae5a1a97a880],[20539,20535,24627,1332,936,26,34,18,14,6,2,696,21,1432,45,1580,1568,32779,37,41],[]),
(0x6186c003c007f800f0f1e7bfc0,[0x18e54a1ab7b880,0x250b399857b880,0x18e9291cb7b500,0x25073088128c00,0x250f31d8572c80,0x1cc9291cf43560],[20539,20535,24627,948,26,34,1200,18,10,6,2,29,32783,1688,1568,21,1580,28695,37,57,1720,1816],[0x1ee6b16a4a0e62904100c06800151,0x1ee6b16a20d283984101406a00851,0x1ee6b16a41cc520c4102406c008c1,0x1ed7296c3992820c4101406a00941]),
(0x3c066011c10781e700f1e7bfc0,[0x18a441dcb6bd40,0x194b6950e3bc80,0x1d0f219854ad40,0x188b694ef429c0,0x25846844651460,0x148a7190d3ade0],[20539,20535,24627,1332,1192,30,1060,22,18,10,6,2,25,33,824,49,1564,32783,37,57,53,45,41],[0x1af728e82996920c4103006a000b1,0x1ee6b16a4a0e520c4101806e00c81,0x1af72d093906a3144103006606031,0x18f7356a4a0e62906208005806070]),
(0x170047020e003bf1f8070e39df8,[0x20e6215c363d60,0x1564321ae78ce0,0x1cc82918b7b860,0x1567191ee434c0,0x1483321ae7ace0,0x25846844651460],[20539,24631,24627,692,18,14,38,30,26,6,2,312,1444,33,1328,21,1560,28707],[]),
(0x11e040e3c006398e070771c1df8,[0x14834adca63d00,0x1da61052c43c00,0x146452d897b900,0x2d454a1e373480,0x2d0a291ae4bc60,0x2d4e495a302080],[24635,24631,24627,1460,42,34,26,18,14,6,2,928,1176,37,688,1548,1704,32779,49,45,57,21,1792],[0xed72d2a3158f20d0208006600748]),
(0x12384e021c207f000f0f1e7bfc0,[0x14c44a1a753d60,0x18854a1af52ce0,0x14c449dac52d00,0x18a45a5a853ce0,0x21677a48c299c0,0x25073158b72880,0x20e9591c6600a0,0x148659da950100,0x20e9291cb600c0],[24635,24631,24627,1460,34,30,22,18,10,6,2,1200,25,1296,808,1564,41,37,57,53,436,49,1836,24619,1464,1792,1664],[0x1ac7a56e41d4629062080058004f0,0x1af63969314883a86208005801390,0x16a7b1ae3148941c6208006002470,0x1ee6b16a290693984102007002831,0x16f729ac4a0e62906208005e02870,0x1ed7296c49cc520c4102007004981,0x16e7b1aa3148941c6208005e04b80,0x16f539ac4a0e62906208006005380]),
(0x3807000b808f83e1fe03effc00,[0x1068689817b800,0xc4d600817b900,0x8017110f63460,0x25846844651460],[16443,16439,24627,1204,1060,1464,952,26,22,57,49,14,10,6,28691,2,37,1328],[]),
(0x19e030030001f87e3f3f7ff8000,[0x106e608a17b400,0x148d7098178c00,0x25846844651460],[16439,50,28731,1200,34,30,26,42,18,14,10,6,2,28695,36911,21],[]),
(0x14305800783c003e1f1f3effc00,[0x86d6048b7b800,0x10611018b7b9a0,0xc8b089807b9a0,0x25846844651460],[20539,20535,24627,1076,30,38,1328,22,14,10,6,2,28691,17,32795],[]),
(0x10787000f001f87e3f3f1e78000,[0x865005847b9a0,0x823215c07b1a0,0x11a5089ec38c00,0x440215cd43060],[20535,24635,24627,1204,34,42,26,18,10,6,2,28687,912,688,13,21,45,1576],[]),
(0x12704c023820fe001f1f3effc00,[0x864029c17b1a0,0x106d709417b000,0xc8a005827b9a0,0x25846844651460],[20535,20523,24635,1464,1576,34,1200,26,22,14,10,6,2,564,936,17],[]),
(0x1e000f00f001f87e3f3f7ff8000,[0x1483089a07b1c0,0x885681cc78460,0x25846844651460],[20539,24631,50,1456,42,34,30,26,1208,53,18,14,10,6,2,28695,21],[]),
(0x70066011c03801ff00f1e7bfc0,[0x86b685897b800,0xc4d5a5c17b000,0xc207898d72d20,0x25846844651460],[16443,20535,24627,1332,440,10,6,2,1324,1072,30,33,13,24623,28711,22,18,32795,1844,1080],[]),
(0x6186c003c0607800f0f1e7bfc0,[0xc4e5b1a17a800,0x86b6858a7b800,0x44a701637b1a0,0x25846844651460],[20539,20535,20527,1196,34,1568,26,18,10,6,2,692,1296,13,952,37,28687,49,1208,53,1720],[]),
(0x700660083c07b1e7070e07bfc0,[0xe910d0d7b820,0x868039277b420,0x23409a97b8e0,0x25846844651460,0x8076850e7a460],[16443,20535,24615,1592,1072,30,1436,53,22,18,33,824,10,6,28687,13,1332,41],[]),
(0x6606c0031c03e0e383871c1df8,[0x827401a67b920,0x20e90096e79820,0x4024a1af31dc0,0x25073088128c00,0x1ccd409e152400],[20539,20535,24623,1196,34,1568,26,18,14,6,2,948,37,696,45,28683,29],[]),
(0x6186c0103c07980f0f01e7bfc0,[0xc224a1aa7b800,0xc49029c17b500,0xd0a0892d7b800,0x25846844651460],[20539,20535,20523,1592,1200,34,26,18,10,6,2,28687,948,1440,37,32791,57,1324],[]),
(0x5c0780023c07ae0700fe07bfc0,[0xc4e385407a5a0,0x86d504e07a5c0,0x869685477b800,0xc20509a97b8e0,0x2e489a321d40,0x44d501e3724e0],[20539,20535,24619,1076,1184,22,18,820,10,6,2,1592,1444,940,37,45,1832,13,28687],[]),
(0xf00780007c0fbc1e01f3effc00,[0x10430054e7a5a0,0x82400daa7b920,0x8817354548c00],[20539,54,28675,28715,38,1572,46,57,30,26,22,14,10,6,1076,2,17,28691,49,41,1324],[]),
(0x103c780007c0fbc1e01f3e39c00,[0x9440052d7b860,0x881501ae78d20,0x61125ae29140,0x54220dcd7a400,0x316f3a125538c0,0x80a685c34bc80,0x29110ea73460],[24635,24631,24619,38,46,1572,30,2,6,22,14,780,308,41,1820,57,9,812,1080],[]),
(0x14381e0263f0001e0f70e07bfc0,[0x9030adcd79c00,0xc41381a87adc0,0xceb0890d7b800,0x20ee1892052c20],[20527,24635,1592,1068,30,38,28715,22,18,10,6,2,812,13,1308,28687,53],[]),
(0x1f00007c07cf03c1e01f3effc00,[0xd441016e7a420,0xc444a9c178160,0x2d49189e161000,0x25846844651460],[24635,24623,42,38,1700,50,30,26,22,45,14,10,6,2,568,36899],[]),
(0xc03cf000e260670070771c1df8,[0x25c8290eb33c60,0x82a601a77acc0,0x44c029667b4e0,0x18ec509004bc20,0x250c28ccb3b880],[20527,24635,1336,1196,34,26,952,18,14,6,2,28683,1704,1456,1568,9,1412,45,32791,1816,49,1844],[]),
(0x4cc5e001e33000e0760c039df8,[0x1d0c1054b4bc00,0x29273158443860,0x20eb0306122440,0x2b609a87b8e0,0x248a298ee40de0,0x80c585e773500],[20515,30,24635,540,14,1420,38,22,6,2,17,1336,33,28683,45,49,57,9,53,564,25,1828],[]),
(0x5e0730041c03c70073871c1df8,[0x448029a67b8e0,0x18ea105885bc00,0x2d8951ca823cc0,0x18e862c2312920,0x190a49c4c03d60,0x312f194ce3ac80,0x44a021c67b4e0,0x256f190ed430a0,0x28e6409815bc00,0x1cca4096163c00,0x3163790ee324a0],[24635,24631,24627,1076,26,18,14,6,2,944,1440,29,1560,696,1696,41,33,9,932,1832,1592],[0x18e7a1ab524e61040520c07000dc0]),
(0x7c05e021c00781e0f70e07bfc0,[0xc41601a87b8e0,0xd820050d79dc0,0xc4c081c77b500,0x2d4f214ed424c0,0x20ec081434ac40,0x2e40c8269d80],[24635,24631,24627,1460,38,30,1068,22,18,10,6,2,1328,33,824,13,57,436,1572],[]),
(0xf807c0003c079e0f0f01e7bfc0,[0xc40505c96bd00,0x2928189815bc00,0x61521ab70920,0x250a0818359040,0x823401ca69120],[24635,54,28675,46,28723,38,34,26,22,18,10,6,2,1324,13,948,41,57,49,436,1572,1808],[0x18b539e941c62080c523406000f01,0x1ac5bdca4a0e62906208006401f00,0x1af7316a4a0e6290620800620600f,0x1ec5a928398a41b9a208007206017]),
(0x18039f027031c00e073871c1df8,[0x20e61054b4bc00,0x29c92150c3bc60,0x44042da663ce0,0x1d06589c14bc00,0x18e81b82902d40],[24635,24627,1464,1328,38,30,26,18,14,6,2,1060,33,1708,57,692,1536,49,41,9,1308,28683,53,1676],[0x10e6a96c7948310407324070003c1,0x18f72daa4a0e629062080074049c0]),
(0x70051826000f83fe01f3effc00,[0xd210088e7b1a0,0x403491cc7b440,0x25073088128c00],[16443,20535,20531,1460,1196,1080,30,49,824,22,57,53,14,10,2,28691,17,28679],[]),
(0x53051826000fc3f801f3effc00,[0xc44601a17a5c0,0xc81035897b840,0x25073088128c00],[20539,20535,20531,1460,1196,30,1080,37,22,14,10,6,2,28691,816,57,17],[]),
(0x1f0007007001f87e3f3f7ff8000,[0x8a02046c73da0,0x106e608a17b400,0x148d7098178c00,0x25846844651460],[20535,50,24635,1456,42,38,30,26,53,1080,18,14,10,6,2,28695],[]),
(0xe002cc0c3c079e0c0c01e7bfc0,[0x4491b9407b500,0x469129c07b500,0x82a721a978060,0x28e26b92122c00],[16443,20519,34,24631,1440,1324,952,26,37,18,53,672,6,2,9,28683,21],[])]

set_option maxRecDepth 9999 in
private def da_15_2 : Ds := [
(0xc0c398181c03b01801f3effc00,[0x82a181c47b520,0x824481a37b940,0x9447046d7a400,0x25846844651460],[20539,20523,38,24631,1444,556,14,30,41,22,6,2,28683,1080,1548,17,28699,53,9,1336],[]),
(0xa182cc0c3e07980c0c01e7bfc0,[0x9c90046a7b500,0xc4a4a1a17b800,0xd0a0892d7b800,0x28e26b92122c00],[20539,20523,1464,1704,1196,34,26,18,10,6,2,672,28687,32799,21,37,13],[]),
(0x70061c1600c001ff00f1e7bfc0,[0x86b685897b800,0xc4d5a5c17b000,0x14ca711677b100,0x25846844651460],[16443,20531,20527,1720,1332,440,10,6,2,25,812,22,18,13,28711,37],[]),
(0x66060e1c018000ec7c771c1df8,[0x447601a67b960,0x148e50d887ad20,0x1469591cf43140,0x25846844651460,0x106a715e95b100],[20539,20531,20527,1720,1332,34,1204,45,26,18,14,6,2,684,312,9,1420,1840,28703],[]),
(0x78068c13006001e0ff01e7bfc0,[0xc41601a87b960,0x86b685887b800,0x40e589ac32060],[20539,20531,20527,1324,1704,26,948,18,10,6,2,688,684,28687,33,57,13,1076,49],[]),
(0x5c061c16020041e700f1e7bfc0,[0xc4d585c07b120,0x4607adac72440,0x25846844651460],[16431,20539,1720,812,22,18,1552,30,1076,49,37,428,10,53,6,32811,13,21,33,2,1180],[]),
(0xf005e0003cf80e0700f1e7bfc0,[0x82050dab73d20,0x86b005a97b940,0xc02505af72d20,0x21872994e4bc80,0x25846844651460,0x82058de973540],[20539,24631,24619,38,1060,30,22,18,10,6,2,28687,13,1308,820,1080,1456,1796,28723,49],[]),
(0xc706381c038003e1f1f3effc00,[0x1062081cc7b560,0xc440056e7b1a0,0x8011918e2ada0,0x2e611036ac40],[24635,54,24627,46,38,34,1332,26,22,14,10,6,2,940,17,1556,28691,57,49],[]),
(0x14c019c383c38301800f1e7bfc0,[0x3949188c123c00,0x254e58cc02bc40,0x443525a07adc0,0x25846844651460],[20539,20523,38,24623,1592,30,1068,41,22,18,10,6,2,440,25,804,28727,13,49],[]),
(0x1c701c01c038003e1f1f3effc00,[0x8036342f72c80,0x10436adcc78020,0x25846844651460],[20535,50,46,28731,940,26,22,38,34,53,1336,14,10,6,2,29,28691,17,57],[]),
(0x1f80fc01fc3f8fe0f0f1e00000,[0x18a4189213bc00,0xc40305c56bc80,0x18a40812341c40,0x1d2a3216563c80,0x823201c66a8a0],[24603,22,18,28731,54,46,42,1588,34,30,10,6,2,25,1172,37,13,57,440,1832],[0x1cc59483525e839841034072000f1,0x1ec5a0e67292520c41034076001f1,0x1ee6b16a4a0e629062080078003f0]),
(0xcc047c003f3831f8f00007bfc0,[0x8013a1af72c60,0x8600ada773d00,0x19842a90e3bd20,0x18ac7110a3bd20,0x2b734e342440,0xc4b381a87b820,0x4401adc87b4e0],[20539,20515,30,28727,796,22,18,38,10,6,2,25,28687,33,13,1336,28719,49,440,1580],[]),
(0x9e04ce001de3f8e000071c1df8,[0x22399c87b520,0x15835912e43d40,0x1cc96898143c00,0x250f00981298e0,0x11837ad0e49540,0x25846844651460],[20519,34,24635,24627,312,6,2,42,26,18,14,9,28695,1792,1456,1704,1460,28703,1560],[]),
(0x9980fc330187e1e00001e7bfc0,[0x462031c87b520,0xd820812e7a1a0,0xc22481ae7b100,0x440431a470d20,0x250c080a321840],[20519,34,24635,24627,952,26,42,18,10,6,2,28687,13,688,29,37,1460,1704,53],[]),
(0x4f847c203f0031f8f00007bfc0,[0xc4102dc77b500,0x2d07188c123c00,0x2d07080c329040,0x46b101a87b8e0],[20527,20515,30,28731,1592,1708,38,22,18,10,6,2,796,13,440,33,53,49,1072,1828],[]),
(0x70017c0e3cc781e7000007bfc0,[0x90e4806d79c20,0x462401e76a5c0,0x25846844651460,0x1233a04e6bc20],[16443,16419,30,24615,1592,1712,1308,33,796,22,18,57,53,25,10,6,2,28687,13,49],[]),
(0x5801bc1c3e0780000f01e7bfc0,[0xc4a681e14a1c0,0x82e48daa7a000,0x24627198b28540,0x4a68d2e7a020],[16443,16427,16423,1720,1460,440,10,6,2,37,45,29,932,26,41,680,13,32819],[]),
(0x16000fc1c3d879e000001e7bfc0,[0x212e398650bc80,0xc4a725a078500,0x25846844651460,0x3928188a123c00],[16443,16423,34,28715,1592,1712,928,26,37,22,18,10,6,28687,2,13],[]),
(0x7f0387f87c00000001f3effc00,[0x116110d4e4bc00,0x256a208a140060],[16431,42,38,28707,30,26,22,50,36919,45,1840,17,14,10,6,2,33,1060,28691],[]),
(0x180001ffe003f8fe7f7ffe00000,[0x144020ccc73c20,0x148c188c17b800,0x4432b1c0390c0],[12347,28723,1464,42,38,34,30,22,18,14,10,6,2,28699,25],[]),
(0x10f0780007c0f83e1f1f3effc00,[0x312b3214f714e0,0x2d4c29dc67a500,0x2d4941dc6030a0,0x15074b1eb69940,0x29255b008338e0],[24635,24631,1592,46,42,38,30,26,22,1076,1684,57,564,14,10,33,6,2],[]),
(0x1c001e001fc3f8fe7f7ffe00000,[0x1864100a17b5c0,0x25846844651460],[16443,24631,1336,38,34,30,46,1588,22,18,14,10,6,2,28699,25],[]),
(0x11c070001fc3f8fe7f7ffe00000,[0x1843284807b9a0,0x25846844651460],[20539,20535,1592,46,42,820,22,18,14,10,6,2,53,36903,25,57],[]),
(0xff87fc7fcffbffff000000000,[0x20e6208a178c00,0x25846844651460],[28707,30,26,22,18,14,10,6,2,41019,41015,41011,41007,41003,1196,33],[0x1ee6b16a4a0e62906208001c001ff]),
(0x7801c3efc0079e000001e7bfc0,[0x8034a18f72820,0x10e1852c22840,0xc02505c97b100,0x10c559dc87b520,0xc41501e973100],[16423,34,20539,28719,440,10,6,2,26,22,18,13,29,28703,416,1712,37,1720],[]),
(0x7c01fc383c38000000f1e7bfc0,[0xc40585ca7b520,0x86b081aa7b920,0x8034a9af72c20,0x25073088128c00,0x462581e973540],[16427,38,24635,24623,824,22,18,30,10,6,2,25,28687,13,28707,808],[]),
(0x7381fc383cc0000000f1e7bfc0,[0xc02505af72d20,0x462581ea73520,0x15062258b79d40,0x25846844651460],[16427,38,20527,28731,1080,30,1708,41,1588,420,10,6,2,33,13,28699,22,18,57],[]),
(0xe0fff80000000001f1f3effc00,[0x2d8a190a248020,0x4825bc036b140],[12339,46,42,28711,34,30,26,22,28691,14,17,10,6,2,37,1200,1720],[]),
(0x8604c03000a3d7047b80fc1df8,[0x156448dec6b8e0,0x4467298d7a000,0x1cd4098618540,0x146b625c76bc80,0x44a321a0731e0,0x10a968ceb7b1c0],[16443,16439,20531,28719,304,6,2,18,14,28695,9,21,57,53,1060,1184,1080,920,820,29,1200],[]),
(0x184c0c03000bc50e7887c039df8,[0x44969dc07ad80,0xc8c515e63b500,0x2c588a96b8e0,0x829680eb7b1c0,0x2b61dcd7a440],[16439,16435,24635,24607,824,22,14,540,53,6,2,25,9,308,1060,28711,49,33,908,29,1200],[]),
(0x18438c03000a3d7047b881c1df8,[0x4c2681077a980,0x148969dcc7ac60,0x34ec104861bc00,0x25846844651460,0x14893ad83735e0],[16439,16435,20511,28731,824,284,6,2,1460,49,28707,18,14,692,1332,28711,41,1816],[]),
(0x5404e03000b841e700f1e7bfc0,[0x86b605a97b800,0x82e581837a5a0,0x24627198b28540],[16443,16435,20535,944,440,10,6,2,28719,41,816,22,1080,13,28715,28711,25],[]),
(0x6404e03000b841e700f1e7bfc0,[0x150a710ed7b0c0,0x9c11818b7a5a0,0x80d60d6e7a420,0x25846844651460],[16443,16435,20535,944,1436,1080,816,22,49,18,37,45,1184,25,32811,432,53,10,6],[])]

set_option maxRecDepth 9999 in
private def da_15_3 : Ds := [
(0x7004e03000f801e700f1e7bfc0,[0xc2b709207b1a0,0x82e581837a5a0,0xcae6b08040540],[16443,16435,20535,1332,440,10,6,2,49,30,28707,33,41,13,22,18,37,28699,1080,816],[]),
(0x8c04983000bc50f1807f039df8,[0x8277018d7a560,0x967081ac7b920,0x969700ec7b420,0x25073088128c00,0x4772d814bda0,0x106573d0a634c0],[16443,20535,20531,24615,1076,312,6,2,824,22,28703,9,14,17,53,560,33,28719,49,37],[]),
(0x881cb03000f841f300c1e7bfc0,[0xd69105cc7b400,0x1548399ac7b880,0x14e8711ed61940,0xc296adee60040,0x1cce4152a63c80,0x10aa61da673d00,0x25846844651460,0x40d4890b63c60],[20539,20535,20531,24615,1076,2,160,26,18,10,53,57,688,932,1828,1448,1176,1336,29,5,28687,49,1324],[]),
(0x84c4983000bc50f1887c039df8,[0x8296ad8e79c00,0x967081ac7b920,0x2146191cc7b4a0,0x20ca790ad73060,0x1cd1058742560,0x106c514e86bcc0],[20539,20535,20531,24615,1076,2,6,28683,22,14,564,9,1324,304,57,824,908,1824,1172,17,1676,49,1696],[]),
(0x8704e03000ec44e58270e3e1f8,[0x82e2812b7b1a0,0x4ad4804e7b160,0x11461a1ac7b8e0,0x2d4886573160,0x52572ded60800,0x457358b4bc20,0x969700ac7b420],[20539,20535,20531,24615,820,2,6,28683,1080,664,49,14,9,568,17,21,1536,29,932,692,1180,304,1072],[]),
(0x9604e03000dc48e38470fc1df8,[0x8c15818e7a5a0,0x10655398f3a1a0,0x560309cc7b520,0x4cb0092e7b1a0,0x106e6154f69d00,0x44c034c34adc0,0x10676a90f638a0,0x1548690ec78dc0],[20539,20535,20531,28719,688,18,14,6,2,304,9,28715,1080,1184,796,1536,932,1688,53],[]),
(0x18818b03000f841f300c1e7bfc0,[0x14ea621cd79880,0x40c58d026bd20,0x869681cc7ac20,0x9ac185c922c00,0x10ca620ed73ca0,0x1cce4152a63c80],[16435,20535,24635,24615,1332,432,10,26,18,692,21,2,1024,53,160,944,37,1448,1704,41],[]),
(0x184c0983000bc50f1887c039df8,[0x82b601c77a5a0,0xc8c518e86bca0,0xe20ad8e7b520,0x1dac5886920020],[16435,20535,24635,24615,1332,304,6,2,1072,28719,41,9,22,816,14,25,53,540,908,37,948,45],[]),
(0x5804cc30007841ec00f1e7bfc0,[0x86b605a97b800,0x86c581c17b520,0x1cce411ac028a0],[16443,16435,24631,1072,440,10,6,2,28719,696,41,944,26,13,29],[]),
(0x6804cc30007841ec00f1e7bfc0,[0x82e581837a5a0,0x14e87114979980,0x25073088128c00,0xc20489ec6adc0],[16443,16435,20519,24631,1072,1440,952,26,57,37,676,18,21,10,6,2,28687,432,53,29],[]),
(0x86048e3000dc48f80470fc1df8,[0x8267018b7a5a0,0xc8e3952a7b100,0x25073088128c00,0x10a878d8772540],[16443,20531,1720,20519,1076,948,312,6,2,37,696,29,28699,9,18,53,21,14,49,33,45],[]),
(0x84c481f000c3cf18078c039df8,[0x44c521277b800,0x82a601c87a4e0,0x1964495ac7b860,0x18ab611a373d20,0x25846844651460,0x19647146c7b520],[20539,20531,1720,20519,1076,2,6,292,816,22,28715,14,57,28691,25,33,1448,45,37,29],[]),
(0x8704963000ec44f80270e3e1f8,[0x82d480ab7b1c0,0x8296ad8e79400,0x969015cc7b420,0x8296818b2bdc0,0x214720dac7b8c0,0x25846844651460,0x10687998772540],[20539,20531,20519,24631,1076,2,6,28683,948,49,9,14,548,788,1324,53,25,668,37,45,33,28719,1072],[]),
(0x8e048e30007c60ec0380e39df8,[0x4496818e7a160,0x148a60dc67a4e0,0x44b601a873d20,0x8086ad2f63820,0x25846844651460],[20539,20531,1720,20519,948,26,18,14,6,2,312,1448,1060,45,28715,37,304,9,28695,57,1048,29,53,1164],[]),
(0x9c04c63000bc50e6007f039df8,[0x8e15818e7a5a0,0x1945191ac7b900,0x82772d2063da0,0x8eb0052e7b1a0,0x18ae60d4f6a080,0x25846844651460],[20539,20531,24631,24615,820,22,14,6,2,304,1324,568,1444,1684,28703,1804,53],[]),
(0x981ccc3000f841ec00c1e7bfc0,[0x1d46215ac7b900,0x52010d0d7b160,0x963005cc7b520,0x1cce6154f6a080,0x15043a92e63cc0,0x18ea615a873c80,0x18e87280563480],[20531,24635,24631,24615,948,26,18,10,2,432,1324,1444,160,1024,1688,1800,1064,41],[]),
(0x94c4c63000bc50e6087c039df8,[0x56201dcc7b520,0x25871048b1bc00,0x1945221ac73c60,0x8eb0812e7b1a0,0x40d6096f724e0,0x1945191cc6bd00,0x82b601a97b8e0,0x40b609c96bce0,0x25846844651460],[20531,24635,24631,24615,820,22,14,6,2,304,1324,1444,540,24607,1540,1080,1448],[]),
(0x6404bc3000b841f000f1e7bfc0,[0xc22039697b580,0x3989104a323c00,0x5c96818b20c40,0x86b625a17b800],[16443,16435,16423,28727,1076,1444,824,22,18,49,10,6,2,29,28687,13,37],[]),
(0x94c49e3000bc50f0087c039df8,[0x4e202d8e7a5a0,0x162385cc7b520,0x967081ac7b920,0x14c8491c353d80,0x106c518e54bd00,0x150620dc97a980,0x25846844651460],[20531,20519,24635,24607,824,22,14,6,2,304,1324,37,1444,9,1080,1812,540,1696,908],[]),
(0x943c91f000a3d7100b881c1df8,[0x116538dcc7b520,0x30e9104a623c00,0x4c2031477a120,0x8cc005077a920,0x263894c43d20,0x25073088128c00,0x25872144b03c60],[20531,20519,20511,28731,824,2,6,284,18,14,1072,696,1692,33,688,28719,41],[]),
(0x8b84f0300069e5813035860f1e,[0x1ccc5010e49020,0xd69115cc7b500,0x547201cc7b4c0,0xd65489ac7b900,0x19872050a4bc00,0xc4b625a873ca0,0x1ccc5050f49000,0xe47058d33d40,0x188c51ca043c20,0x540219cc6bce0],[20531,24635,10,2,176,1448,33,692,1068,25,5,45],[]),
(0x1e00031cce1e0780070771c1df8,[0x11a32a56e53d00,0x44c71d6653c00,0x1cce6092143c00,0x58011d6e53cc0,0x10654256f535c0,0x25846844651460,0x14644a16f539a0],[20539,24623,42,28727,312,6,2,14,18,34,26,928,1176,696,1588,57,37,944,29],[0x10f734e662d492906208007a043c0]),
(0x1e00031cce183e0ec0c071c1df8,[0x25c82144d03c60,0x1d860896e53c00,0x11a32a56e53d00,0x250e694440bc60,0x18ec7056053c40,0x1c23990c4a820],[20539,24615,34,28727,952,26,42,18,14,6,2,696,1432,288,1588,53,9,49,1712],[0x10e6bce662d491040520c07204307,0x1ee6b128398a41896a08007c0430b]),
(0x1300e03800ac14e0727b03e1f8,[0x967700ac7b420,0x11067b14d4b860,0x1cd3ad8518820,0x106a6350f4b8c0],[16443,16439,16435,24623,1072,692,1336,57,944,49,436,53,6,28683,45,41,2,33,25,820,9],[]),
(0x2a00e038009c10e470771c1df8,[0x4477b0ce5b400,0x966680ec7b820,0x25846844651460],[16443,16439,16435,24623,1072,928,1332,53,808,57,49,696,18,21,29,14,45,25,9,28711,6,2,28683],[]),
(0x18218e03800b811e0f0fe063fc0,[0xd67685cc78800,0x40c58cc27b4e0,0xc47685c05bd80,0x2c58cc76bc40,0x1548691cc4bcc0,0x1486721af62920,0x2c10daf32ce0,0x150a6112d7b8c0,0x25846844651460],[20535,20531,24635,24623,1072,2,18,10,688,440,768,5,1332,928,53,28679,932,1180,1800,1176],[]),
(0x181c0e03800ac14e2727b1381f8,[0x447681c57ad80,0x8a1381ae7b160,0x8e50816d7b980,0x1948691cc4bc60,0x30ad388811bc00,0x25846844651460],[20535,20531,24635,24623,1072,2,6,14,28683,1332,532,928,45,49,1180,9,24599,1704,1816,824,21,820],[]),
(0xb85302c0216026d3835860f1e,[0x2b61da47b8c0,0x86a6a5857b900,0x567201cc7b4c0,0xd2e289ac7a140,0x1548188cd7b120,0x40c591c67b4e0,0xd25709ec43540,0xcae6b08040540,0xca96090e6bd40],[20539,20535,20531,24623,688,2,28679,10,53,432,57,936,788,1304,544,29,1076,692,1336],[]),
(0x2a05302c021c00ec78771c1df8,[0x148870d497b1a0,0x44b61da67b800,0x44b619a773c00,0xdac411ca024a0,0x44b61da673c00],[16443,20535,20531,24623,688,18,14,45,6,2,28683,21,952,28707,37,308,29,800],[]),
(0x2e05302c021c00ec70771c1df8,[0x44c581c77b4c0,0x82b601a67b8e0,0xcaa6a5887b880,0x148870d497b1a0,0x161399ac72040,0xc8a6958973d00],[20539,20535,20531,1076,1440,2,6,28683,688,18,14,37,49,308,1664],[]),
(0x6a05302c001c00ec78771c1df8,[0x44b61da67b800,0x148a6a5837b900,0x148d50dc87b120,0xcae6b08040540,0xc8a6958973d00],[20539,20535,20531,1460,688,18,14,6,2,300,308,1324,37,28711,28707,57,29,1552,33],[]),
(0x901d0c23030620730cc679b31e,[0x1cce4896a7b460,0xc4971d8d7a8c0,0xd2231d8e53da0,0x202b7940e6b080,0x2c595246bd00,0x25846844651460,0xd2a69d8e788c0,0x40b63da542480],[20539,20535,24627,24623,432,10,26,18,2,57,696,1152,53,28679,13,1432,1296,29,1808,41,940,1720,1824],[])]

set_option maxRecDepth 9999 in
private def da_15_4 : Ds := [
(0x88650c23030620733c0679b31e,[0x568215ac7b800,0x10ac585487b800,0x40b615a873c80,0x1ccd50d6973c40,0x246a69d8e13cc0,0x396f004c43b4a0,0x25846844651460],[20539,20535,24627,24623,1200,2,26,18,10,940,57,53,180,1296,416,13,1032,21,49,688,1432,1076],[]),
(0xb8504ec0216180d3835860f1e,[0xd4e4098d79520,0x2b611c67a8e0,0xd257090c7b540,0x40c311cf52ce0,0xc4d515c97b100,0x1d6e205ac49800,0x2459d46639e0],[20539,20531,20523,24631,948,2,168,10,49,432,41,24623,544,788,1048,656,816,53,1196,25,33],[]),
(0x2c05262c02038c0f8780e39df8,[0x448701497b1a0,0x106c5b8ef514c0,0x18ae391a35bd80,0x40e4098d2a920,0x4d505c97b100],[16443,20531,24631,24623,304,6,2,22,14,568,28707,9,1464,29,28699,37,928,17,1208],[]),
(0x28c5262c02038c0f8e00e39df8,[0x44a6a5887b800,0x44d501c87b120,0xc8b61d067a8a0,0x14cb611a773c60,0x92a7010c7b420,0x15cc59823034e0],[20539,20531,24631,24623,304,6,2,22,14,9,556,1036,952,820,33,1440,1308,29,560],[]),
(0x2e0510ec02460607333666331e,[0x1165081ac7b8c0,0x26715447b160,0xc4d51dc87b120,0x2c5954433dc0,0xc4a6a5887b8e0,0x4c02ad4e63c80,0x25846844651460,0x148b799c16b000],[20539,20531,24631,24623,944,2,18,10,432,692,1280,1208,49,1544,28679,1680,796,5,21,1192],[]),
(0x3c05862602038c00778f039df8,[0x82d501c77b100,0x44a681887b8e0,0x18ab60da47b920,0x38ac5982403460,0xc89715467b160,0x40241d8f729a0],[20539,20531,24631,1200,312,6,2,30,22,14,804,1464,1068,33,1436,552,57,17,25,820,1180,1792],[]),
(0x4c05262c02038c0f8780e39df8,[0x9217010c7b540,0x44a6a5887b800,0x2a6898973d00,0x25846844651460],[16443,20531,20523,24631,820,22,14,552,41,6,2,928,28683,9,28707,1444,53,304,1208,29],[]),
(0x48c5262c02038c0f8e00e39df8,[0x9217010c7b540,0x82e425807a9a0,0x8296010a6bdc0,0x9ca485e863400,0x25846844651460],[20539,20531,20523,24631,820,22,14,6,2,28683,41,544,1444,9,24611,53,304,57,17,33,28711,1812,1820,1292],[]),
(0x4b050e2c0203980f8980e39df8,[0x448701497b1a0,0x44d501c97b100,0x9c9081487b1a0,0x1ca6858818920,0x9217010c7b540,0x2a6a18973c40,0x398a0806923c40],[20539,20531,20523,24631,948,2,6,28683,1064,568,14,49,9,17,53,45,41,37,1720,1688,816],[]),
(0x5c05862602038c00778f039df8,[0x44a681877b900,0x10c97316a79460,0x82a6a1c763c00,0x4a6858773d00,0x25846844651460,0x14cb60da47b920],[20539,20531,20523,24631,820,22,30,14,6,2,17,28683,1064,1200,41,1536,1316,304,49,28691,1720],[]),
(0xb01d40e3030606130cc679b31e,[0x1da61896a7b920,0x92331d8e7a9a0,0x5802a14b4bc80,0x18ed50d6973c40,0x148b605a873c00,0x254610c2d030e0,0x40c595444bd00,0x8697198753da0,0xce27a4cc73540],[24635,24631,24627,26,28703,18,10,2,1432,432,1544,692,164,1312,1700,172,1680,1304,1064,1408,57,1080],[]),
(0xb05302c006c63027074e3e1f8,[0x44a6ad857b800,0x44b629a57b800,0x4ad5080e7b160,0x44a6b1657b800,0x28e26b92122c00],[16443,20535,20531,24623,560,14,6,2,28683,936,24619,9,17,692,53,1208,49],[]),
(0xac50c2c00787800f071e3bdc0,[0x44e1816a7b580,0x462501ae7ad80,0x82a6818e78d60,0x1cb629a348820,0x1617086c7b540,0x40e1a9a27ad80,0x963081ac7b940],[20539,20535,20531,20495,1208,2,6,28683,952,57,13,9,49,53,24623],[]),
(0x2b05302c006c43027074e3e1f8,[0x44a6ad857b800,0x44d515cb7b000,0x112670d0c7b4e0,0x965081ac7b940,0xcae6b08040540,0x8ac6814e7ac20,0x80d6056f728a0],[20539,20535,20531,1076,1440,2,6,28683,560,14,45,664,936,24619,692,41,1208,952],[]),
(0x6805c02301181e00f0f1e7bfc0,[0x86a6858b7b800,0x82b60da07b940,0xcae6b08040540,0x148969d8e43cc0],[16443,20535,20531,1072,440,10,6,2,952,28715,37,26,33,13,692,18,688,21],[]),
(0x61850c2c00607800f0f1e7bfc0,[0x86a6858b7b800,0x86d605607a9c0,0x86c585ca7b400,0x25073088128c00],[20539,20535,20531,1460,944,26,34,18,10,6,2,428,948,684,13,21,28711,57,49],[]),
(0x6a05302c00584600f0f1e7bfc0,[0x86e501a17ad80,0xc4a6818b7b820,0x44b60da07b940,0x25846844651460],[20539,20535,20531,1076,1312,2,6,10,18,692,1208,432,21,13,1064,816,57,952,24623,45,33,688],[]),
(0x93050626003c3c198070e39df8,[0x8297018b7a9a0,0x562501ac7b920,0x20ee311af59460,0x396d509013bc00,0x25846844651460],[20539,20535,24627,24623,1068,30,22,14,6,2,304,9,1292,53,568,820,41,1172,45,1804,1436,24619,57],[]),
(0x14c46638003c30f0760c039df8,[0x447701687b580,0x9015818d79dc0,0x562401ac7b8e0,0x40e3a1a22ad80,0x44b601a873ce0,0x968005cc7b4e0,0x20ec588811bc00],[20539,20531,24631,24623,816,22,14,6,2,28683,9,560,57,29,1036,45,33,544,824,1324],[]),
(0x50c58626023000e071f3effc00,[0x44c581c37b480,0x1d09719657b540,0x292c4146e21cc0,0x106c5892153c00],[20539,20531,24631,1200,312,6,2,30,22,14,816,1436,1060,53,1196,25,1792,41,17,28691,37,9,1292],[]),
(0x1f0007801e03c03e1f1f3e39c00,[0x5a02098e5bc60,0x11c3088cd2bc00,0x106e688c12bc00,0x82d701845bc60,0x41191855b5c0,0x316f4a8480b4e0,0x40d70d8459c40,0x14cf3a0891b940,0x18ae52067225e0],[24635,24631,1080,30,46,24627,38,2,6,22,14,564,57,780,53,300,9,1564,17,49,1700,1068,1820],[]),
(0x96046320c306387033061e0cde,[0x218e3046b11c00,0x28697158d78880,0x10ae4a9627b460,0xc4e4a9057b080,0x40b619cf6a0e0,0x292510dee6b080,0xd22290ee63d40,0x2b61dc66bd00,0x1489729a35bc40],[20539,24631,24627,18,10,2,13,184,1576,1176,21,29,1180,1080,684,1424,1700,53],[]),
(0x9584782033c00e64313066331e,[0x18ac584ee41000,0x566201cc7b4a0,0x564301ac7b8a0,0x290970d8d3bc40,0x1d28231461bca0,0x158649c0f09100,0x40b611c66bca0,0x1584018eb4a020,0x30a649c0a09100,0x24e450d8d2a040,0xd427b4eb425c0,0x18ac591013bc00],[24635,24631,24627,10,2,21,1576,1204,1080,428,1680,800,548,540,1816,49,904,29,17,1428,1328,412,1536],[]),
(0x94c46621830c30f0760c039df8,[0x50202d8d79dc0,0x562401ac7b8e0,0x968081cc7b4e0,0x8286818b3bdc0,0x286b9823a960,0x248f2a98d38cc0,0x106f4a8e6430a0,0x28cf48dac71480,0x82b638e07a1a0,0x28af1a5ac71880],[24635,24631,24627,22,28699,14,6,2,1428,1328,544,940,1036,29,9,53,1180,1700,57,1080,1832,308,33,45],[]),
(0x7049626022c44f80270e3e1f8,[0x40d4b8ab7b040,0x258e284821bc00,0x44b625a57b800,0xcae6b08040540,0xcc8611ee3a540],[16443,20531,20519,24631,1332,1444,14,560,37,45,2,28679,1080,692,5,41,53,29,9],[]),
(0x5c49626022c44f80270f381f8,[0x825701a97ad80,0x5cc580457b520,0x24ac588811bc00,0x9c9081657b580,0xcae6b08040540,0x106a4bce641580],[20539,20531,20519,20503,1336,2,6,28683,1080,57,14,1440,9,940,17,21,548,24631,33,53,1840],[]),
(0x47049626020c44f80270e3e1f8,[0x44b625a57b800,0x25cc104851bc00,0x312e288811bc00,0x82c595c07b520,0x25846844651460],[20539,20531,20519,24631,1332,2,6,28683,14,548,812,37,21,25,692,1080,816,57,9,53,1432,1720,916],[]),
(0x4e04cc23021841ec00f1e7bfc0,[0xc410396c7b520,0x392c188a123c00,0x82e58d8d7a400,0x25846844651460],[20539,20531,20519,24631,1332,26,948,49,18,10,6,2,696,28687,33,13,24623,53,1068,45,1328],[]),
(0x5804cc23021841ec00f1e7bfc0,[0x86b605a97b800,0x86c581c17b520,0x449701637b580,0x25073088128c00],[16443,20531,24631,1072,440,10,6,2,696,18,24623,29,26,13,940,952,1168],[]),
(0x5184cc23028041ec00f1e7bfc0,[0x86d605607a5c0,0x86c585c97b400,0x4021adcf63520,0xcae6b08040540],[20539,20531,20527,1080,1328,2,6,10,428,688,18,24631,29,26,13,940,952,57,49,1592],[]),
(0x54049c26023841f000f1e7bfc0,[0x8696858b7b800,0x86b605a97b800,0xc2d489c07b160,0x25846844651460],[16443,20531,20519,1720,1332,948,440,10,6,2,25,22,1068,804,29,28719,13,568,41],[]),
(0x5c049c26023841e000f1e7bfc0,[0x44e481a37ad80,0x148a4a18673ce0,0x154c391e9720c0,0x25846844651460],[16423,20539,1720,1332,420,10,6,2,20531,41,1076,30,49,13,33,28719,824,28695,18,25],[])]

set_option maxRecDepth 9999 in
private def da_15_5 : Ds := [
(0xa8048e23021c40ec0f80e39df8,[0x961481ac7b900,0x148a70d877a4c0,0x38c96ac8119c00,0x10a74bd4e33060,0x80872de163520],[16443,20519,24631,1332,312,6,2,26,18,14,9,676,28703,29,940,33,41,1432,1164],[]),
(0x128048e23021c40ec0f80e39df8,[0x448701ac7ad20,0x80b7250f6b020,0x25cc1046822c00],[16443,20531,20519,24623,1328,312,6,2,952,26,28707,9,41,29,49,676,18,45,14,28727,53,1164,1432],[]),
(0x126048e26021c40f80470fc1df8,[0x961481ac799c0,0x44c580c97b5c0,0x10684b94f3b0a0,0x8296818b73cc0,0x25846844651460],[20539,20531,20519,24623,1328,2,6,28683,1068,18,14,9,816,45,676,1824,920,49,28727,1164,57,53,1464,1436],[]),
(0x1301c028626004e07d84e3e1f8,[0x1011316d7b8a0,0x9ae02de861420,0x25846844651460],[16443,16439,20531,20527,1328,692,952,57,568,53,14,45,49,17,28711,33,1060,9,21,28699,28683,6],[]),
(0x14184300c3d87fe000001e7bfc0,[0xc48505207b5c0,0x25846844651460],[16423,34,20539,20535,1592,1328,928,37,26,53,1460,10,6,416,29,2,21,28695,18,57,13],[]),
(0x561862982c000e071f26fcc00,[0x4827006d7ad80,0x40c589c47b460,0x56e181ac78880,0x28e26b92122c00,0x58d2004b78dc0,0x14e61bdab40920,0x1646846c789c0],[20539,20535,20531,20527,1328,2,28679,49,45,552,13,948,41,1208,284,17,5,57,37,648,29,53,9],[]),
(0x1581982832c00260373866331e,[0x4c4700ad7ad80,0x2c599a47b8a0,0x4ce2016d79580,0x86684ae4ad80,0x2c591c57b4c0,0xc4d4a1cf5a8e0,0x58e281eb690c0,0xc487a5a772d40],[20539,20535,20531,20527,1328,2,28679,10,49,428,45,17,29,564,5,57,21,1168,41,53,25],[]),
(0x1430460181f03830181f3effc00,[0x82e6a8801bd20,0x292d708c12bc00,0x82d711404bc60,0x292e689013bc00,0x25846844651460],[20539,20535,1592,1332,38,30,1080,22,14,41,6,2,560,53,804,25,9,28683,57,33],[]),
(0x2c14c28c26001f0fc01e3bdc0,[0x44b621a37b800,0x44c5806d7a1c0,0x28e26b92122c00,0x2d7ad8372040],[16443,20535,20531,20527,1328,1064,6,2,28683,1204,9,944,53,33,28699,29,45,28695,49,28691],[]),
(0x3c14628626004f27c04e381f8,[0x44572d807a1a0,0x44e2816d7a180,0x8ad6056e7a000,0x9c8005857b560,0xcae6b08040540,0x8a80b16e7b400],[20539,20535,20531,20527,1328,2,6,28683,1208,692,53,33,14,9,556,17,952,1036,57,29],[]),
(0x12c14c28c26001f07c01e3bdc0,[0x44b621a37b800,0x44c5806d7a1c0,0x502181cd7ad80,0x9ae0ad8878c00,0x86b0350e7b020,0x25846844651460],[20539,20535,20531,20527,1328,2,6,28683,1064,45,1204,53,944,57,696,420,820,524],[]),
(0x34014628623000f0760f039df8,[0x1c86ad8713c20,0x25846844651460,0x8e05858e43da0],[16443,20535,20531,20527,1328,936,824,22,45,53,14,556,29,57,49,25,1,33,1036,17,28711,28683,9,6,2,932,1684,1556,1420],[]),
(0xa8014c28c26001f0fc01e7bfc0,[0xc287098b7b400,0x44372d8f43400,0xcae6b08040540],[16443,20535,20527,24627,696,18,1040,53,952,26,45,440,10,2,6,32811,13,33,21,49,29],[]),
(0x186020e0ce183ff000000e39df8,[0x80d4a14f63820,0x14665910f4b8e0,0x25073088128c00],[16423,34,20539,24631,1464,288,6,2,37,26,29,948,9,18,14,1560,28695,928,49,21,53,1456],[]),
(0x2581983030f02018c130698f1e,[0x1903395ca7b040,0x48d4816e7a980,0x86851da573cc0,0x5647014c7a5a0,0x35cb6046413c00,0x12c590cd72820,0x20ed30d8e79440,0x4896814e5bd80,0x19ec11dc848ca0],[20539,20535,20531,20523,936,2,28679,10,49,424,57,13,53,808,1816,564,656,29,5],[]),
(0x2581983600360198c130698f1e,[0x48b6014e7a5a0,0xd05708ec7b4c0,0xcce3a18d79440,0x12c590cd72820,0x31ae2046913c00,0x52b6014d791c0,0x112c580ad7a820,0x39ac40c2603c40],[20539,20535,20531,24623,816,2,28679,10,28687,33,21,1176,824,37,53,1064,1680,1440,57],[]),
(0x18c001e1983f003018070e39df8,[0x29a91050e3bc00,0x292d709013bc00,0x44d7018a7ad20,0x29c9104ad33c00,0x25846844651460],[20539,20523,38,24631,568,14,30,22,6,2,292,41,33,9,49,1076,1564,53,1420,1060,17,28699,1072,57,45],[]),
(0x53018636000c0c180070e39df8,[0x18a860d6f6a480,0x80b7052f531a0,0x18a85bc6d224e0,0x29ee4890022c20,0x25846844651460,0x44c5a5cf6a800,0x106663ce9438a0,0x39ed0050c3a840],[20539,20535,20531,20527,568,14,30,22,6,2,25,308,17,37,9,45,1164,41,1076,33,1308,1428,816,1804],[]),
(0x981703c0029826ac0c2760f1e,[0xd65708ec7a9a0,0x86572d877b540,0xcec595ed72840,0x24627198b28540,0x2d4570d0d79c40],[16443,20535,20531,24623,816,692,1208,53,10,37,28687,25,57,45,944,49,1052,41,13,1312,2,28679,33,29],[]),
(0x2981703c0029806ac0c2760f1e,[0xd6e288ec7a9a0,0x4cc4808d7a1c0,0x48d301ee4a180,0xcad389ee62960,0x35cc4806413c20,0x4866810e7a580,0x25846844651460,0x867595ca635e0],[20539,20535,20531,24623,816,2,28679,10,49,692,1208,25,41,37,1316,952,1052,33,552,21,672,28687,1836,1816,1684],[]),
(0x1e00041c31d1c1f0c7f80001df8,[0x10ad70d877a4c0,0x82b701467a0e0,0x1dc62902d03c60,0x18ee694440bc60,0x25073088128c00,0x18ee588a11bc00,0xcad790e933980],[20539,20511,26,24631,1080,18,14,28695,6,2,28683,45,1460,1208,53,29,1456],[]),
(0x3301703c002380e98380ec1df8,[0x10e570d4d7ad80,0x40d4098f71920,0x31cd390450bc60,0x358e2904b0bc60,0x1d6e28d0c7a880,0x25073088128c00,0x8067052f43580,0x28eb33c6921500],[20539,20535,20531,24623,816,2,6,28683,14,45,920,1204,25,21,676,1080,1440,41,17,28691,1684,808],[]),
(0xe002ce0ce0039f0c0c00e39df8,[0x148b70de6424e0,0x10a838d664bdc0,0x106b3152f438e0,0x25073088128c00,0x10af1a0e932dc0],[16443,20519,34,24623,1720,312,6,2,26,37,29,948,9,18,14,21,28695,49,41],[]),
(0x3879c3dfc3f800000001e7bfc0,[0x254810ce133c00,0x1cc4515c96bd00,0x292829047080c0,0x2928080c329040],[20523,38,34,28703,26,22,18,54,46,10,6,2,28687,13,1588,29,1836,41],[0x1ec5a928398a41b84103407a00711]),
(0xa803c028000781ef0f01e7bfc0,[0x14ee519ab7b080,0x1cac711467ada0,0xcae6b08040540,0x18ef515cc5b480],[16443,16435,1464,432,10,6,2,20535,57,45,1068,952,29,26,13,22,18,49,28715,37],[]),
(0x1819bc03c000781ef0f01e7b300,[0x11853982b03540,0x348c780e331420,0x14c46b16151c00,0x308d004e331440,0x148f31c2b03140,0x358f004e331040,0x18110c892b500,0x15a479c2b030c0,0x250f10d6153800,0x3585004c438de0,0xc0f4098e68520],[24631,50,24599,18,42,28719,34,26,10,2,144,5,53,37,640,45,21,13,57,952],[0x1ee5a9286b0e62906208007e00133,0x1ee5a9ac4a062080e629007e00433,0x1ee6b16a4a0e62906208008003033]),
(0xf06260d823060e98180e39df8,[0x82e401897ada0,0x3509104ce2bc00,0x10ea58cce2bd80,0x92e581ac7a020,0x25a8100ab33820],[20539,20527,24631,1332,1196,2,6,22,14,28683,45,568,1068,41,1436,1420,49,28699,9,1336,304],[]),
(0x4cc68607823030f87000039df8,[0x21670888d1bc00,0x20eb6808219420,0x82d581c77b100,0x18a43a14f4b460,0x82b681e8638e0],[20515,30,24635,540,14,22,24603,6,2,17,312,33,49,9,45,25,1332,37,1196,1840,53,41],[]),
(0x4e0601cf03001f038380e39df8,[0x148b68d867b8e0,0x10ad58dc77b0c0,0x828701697b140,0x18ed2150e4ac60,0x40a7898e42d20],[20539,20527,1720,1332,300,6,2,26,18,14,692,28703,29,41,1804,49,696,21],[]),
(0x5e0601cf0200670070771c1df8,[0x148d58dc87b120,0x82a59d8673c00,0x82a581c67b0e0,0x28e26b92122c00,0x212d594c33bc80],[16431,24635,1720,1332,684,18,14,936,26,34,41,28711,49,21,6,2,280],[]),
(0xc86640c3c21859933c0061b31e,[0x1ccd58ca923c40,0x15c4505a833c00,0xc4b69d8943cc0,0x4087156a63c80,0x18ed5a4822b860,0x408729845bca0,0xd623998d43d20,0x11c0514c83b420,0x148e7b426028e0,0x1012296e63ca0,0xd227acc869d80],[24635,24631,24623,1332,26,940,18,10,2,664,1576,29,21,1032,416,912,1432,1408,33,184,1672,53,49,1328],[]),
(0x16038f03ce060180070771c1df8,[0x112558dcd7a140,0x156920d4e7b500,0x1068695ca4bd60,0x28e26b92122c00],[20527,42,24631,24615,34,928,26,18,14,692,296,6,45,2,29,28731,37,57,21,53],[])]

set_option maxRecDepth 9999 in
private def da_15_6 : Ds := [
(0x219c0cfc00781800f0f1e7b300,[0x1cc8215cf6b120,0x350e52ce332440,0x250571d4f234c0,0x40c588af22860,0x1cc56a18f23920,0x282f5888d28060,0x25a83996553880,0x250d3994f591c0],[20523,24635,1592,1704,1192,34,26,2,18,10,37,432,41,21,5,1296,29,53,57,424,49,1800,45,1560],[0x1ee6b16a398a4188204a008200f01,0x1ee6b16a398a44a06208008400f10,0x16f729ac4a0e62906208007e02f00]),
(0x2a043330c186418c3836180cde,[0xd88708c579d20,0x5667014c7b4e0,0xc4e414e463d20,0x2e52ce4619a0,0x1488725437b440,0x24687118d788a0,0x248373cac43440],[16443,24631,24627,24623,1072,952,18,696,10,800,13,2,29,408,1064,21,41,28679,25],[]),
(0x2a840cf03181c06f0a01e7b300,[0x5887008279520,0xc4e425617b400,0x868701496ac20,0x868725407b420,0x58e400a279120,0xdae409617a920],[20539,20515,1464,1568,428,10,2,24583,33,1288,1720,41,424,45,13,29],[]),
(0x2a8430f031e05003323610331e,[0xd07688ce7a920,0x48b6014e798a0,0x58e200eb798a0,0xda9509c67ad00,0x19825910150c00,0x2d4f2146113400,0x8c584ce7a8a0],[20539,20523,1592,424,10,1416,2,24583,13,41,5,57,25,1072,49,544,784,156,1720,428,1680],[]),
(0xaa84cc003c79946c3831863300,[0x9ae50c2903d60,0x5cd29c6613c00,0x1cc56858e23c00,0x10a64b02a3bd00,0x2d4968d8e43c40,0x212a2906613d80,0x10c55302901d00,0x212a2b1661bc80,0xc496b94142c00,0x4e56808233dc0,0x10c5530e90bd00],[24635,24631,24619,696,10,2,1172,820,136,1032,1704,24591,416,512,5,17,1304,25,1828,28723,13,1168,1456,1580,33,672,1564,41,388],[]),
(0x86640cfc000781ef0f0061b300,[0x296d219c2414e0,0x2d4e395af49880,0x250d089cf58060,0x21a672c6412540,0x2d4d29dcf410c0,0x2c73c451a480,0x250e7b40b08d40,0x86f4a0c03b420,0x148c3982b03d40,0x250d7b84a18160],[24635,24631,24623,42,34,26,18,10,2,408,904,144,13,1192,37,5,45,640,29,21,57,53,1440,49,28723,24607,136,1792],[]),
(0x10cc3801660c380e7860c039df8,[0x21a7104891bc00,0x449681c77b100,0x44d731053a400,0x20ed488811bc00,0x82d481887b8e0,0x106a314ef43560],[20535,24635,1336,1588,1064,30,22,2,6,14,816,1316,28683,33,49,41,37,9,45,1196],[]),
(0xaa303130c198603f2b7940000,[0x5c36814479ca0,0x462914d78c20,0x1cd184e47a8a0,0x40e129a3398a0,0x10026bca8184c0],[20539,20535,20523,1588,168,2,5,896,41,304,9,776,49,45,536,25,1464,57,29,1040,1292,28695,53,37,13,256],[]),
(0x2a830c1c3181806c080671b31e,[0xda83892a7b8c0,0x4ae4018d79120,0xccb6894e7a0e0,0x4a87008d7b120,0xccd5890e7a8e0,0x25846844651460,0xc4679daa43960,0x52e215ac7a000],[20539,20535,20519,20515,1464,2,28679,10,13,57,24591,37,17,556,800,1812,25,696,1300,1588,416,41,49,820,1688],[]),
(0x4a830c1c3046180f0a00618cde,[0xd45409c67a480,0x250a6846e13c00,0xce4708ca7b4a0,0x254e404ad12c00,0xcc56888e7a0e0,0x40e5a9af62120,0x35e93b82203060],[20539,20535,20523,1588,424,10,2,13,176,41,1160,560,57,1040,33,696,49,17,29,45,53,37,1336],[]),
(0x9983c3303001806c0c01e7bfc0,[0xc415a1cf02920,0x1cc45a9af638a0,0x2548188a122c00,0x148a424ef33160],[20527,42,20519,34,24635,1568,26,2,18,10,37,672,21,176,936,45,49,29,57,13,1440],[]),
(0x8cc1e1e01f300301860c039df8,[0x44a381c97ad00,0x8e05250e5bc20,0x24627198b28540,0x20ef0298222420,0x14cc7b5444b860],[20523,38,20515,30,24635,1564,22,14,6,2,28683,25,41,804,1464,33,49,540,57,9,45],[]),
(0x2161e03461300800707f038dd8,[0x44d3816e7a980,0x208650dc97aca0,0x146a310497b500,0x4b6054e79da0,0x4eb6384d53c00,0xcae6b08040540,0x16e105ec6a8e0,0x10c9195ca7b500,0x212650dc43bca0,0x96d3846c7a800],[20539,20535,20527,20523,1192,2,28679,57,53,680,13,45,1572,276,568,21,17,41,428,49,33,1080,1824,168],[]),
(0x3181e03581060180313d898f1e,[0x4ec5808d7a9c0,0x35cc5846413c00,0x18a868d4e5bc40,0x56e200ec7a9a0,0x190570d2d53c40,0x25846844651460,0x20c3515cf12d20,0x14c87896353520],[20539,20535,20527,24627,1200,2,28679,10,45,420,57,932,53,820,29,33,5,21,1304,41,1080,1428,548,692,13,680,49,17,824],[]),
(0x1a0c2180780c3b0ff8000039df8,[0x21c7088cd2bc00,0x106d3214f614e0,0x80e624ef43420,0x5a04092e63ce0,0x14c341d6d53880],[20535,20515,30,24635,1464,22,28699,14,6,2,17,564,33,9,28683,25,540,45,1536,57,49,53],[]),
(0x4981e03431200c01303d898f1e,[0xccd415cb7a440,0xd0a3096e79520,0x92e2994d7a060,0xcad4896e7a0c0,0x10eb6054d43c00,0x28e26b92122c00],[20539,20535,20527,684,1336,2,28679,10,57,13,24591,21,1192,37,564,1552,33,952,436,552,928,1460],[]),
(0x4d01e03461200c00707b039df8,[0x110b30d4d7a4a0,0x112e2994d7a060,0x10ab4a1aa79860,0x110650cae6ad20,0x8077056f53580,0xccd411cb7a4a0,0x212a28deb39880],[20539,20535,20527,1208,1572,2,6,28683,14,17,37,556,57,41,45,1316,692,33,29,916,1064],[]),
(0xb81f02f02098582c0c2618f1e,[0xd65708cc79da0,0x54e2012d7a180,0x5447010d7a580,0x35cc58c2503c40,0xcab608ce3bda0,0x1cca58d0e49440,0x398d5046913c00],[20539,24631,24627,24623,1328,10,2,936,1208,536,656,33,29,808,1708,17,1044,672,25,440,53,1336,1460,408],[]),
(0x2a61cc2cc2219004303e60331e,[0x4062158f6b940,0x204b5106539920,0x250a38c8f2ac40,0x1c6d4ac4e621e0,0x40e3118f6a8a0,0x194f10cad22180,0x10ae4240f0a960],[20523,20507,24635,1208,1688,2,18,10,424,13,25,696,21,45,57,53,1460,33,1424,1576,49,664,784,1708,1316,41],[0x6263d0d52d2e398202900820054c]),
(0x33017827820383187183039df8,[0x2147104ce2bc00,0x44e501a87b0e0,0x2cae48d0d39880,0x20ea708c12bc00,0x44a701877b500,0x2c66690ef2b920,0xc8b7a5a6730a0],[20539,24631,24627,24623,1328,30,22,14,568,6,2,296,49,45,33,9,28699,53,1460,1464,560,41,37,1080],[]),
(0x2f01d82d820383098180e39df8,[0x21493984b0bca0,0x35cc5904703c60,0x80a6852f43980,0xd67710cc2bda0,0x18eb514891bd00,0x40e4258f6a840,0x80e505af62120,0x14eb5186923100,0x1d63419aa23ca0,0x4c405c76a540],[24635,24631,24627,22,28699,14,6,2,308,45,29,1464,1308,928,1708,1460,1068,1576,532,1828,288,1328,53,37,948],[]),
(0x11e0401f0e1e078038380e39df8,[0x2dca2144d03c60,0x15a452cee33c60,0x106d714ea33d60,0x10a35a8e0335c0,0x34e62152a43c60,0x312f008ce3a020,0x82f601495b900],[24635,24631,1592,1460,42,34,2,6,26,14,18,944,1696,45,296,53,21,1704,664,29,1408,9,57],[0x1cf5a928080e6189a523007c04c09]),
(0xa0c178278203c0187183039df8,[0x2147104ce2bc00,0x14ca7206022ce0,0x21c7104ca2bc00],[20539,20523,1720,1460,808,22,30,14,6,2,308,25,57,9,17,53,45,41,49,33,37,1200,1440],[]),
(0xa8613c23c281c01c3301860cde,[0x10aa7186012ce0,0x1cca5942f43880,0x148b788e372920,0x148b3986f4a9c0,0x1166189ca3a4a0,0x25637b4ac23840,0x408399af63940,0x5076814e331e0],[20523,24635,1720,1460,680,18,26,2,10,13,180,29,21,53,33,1432,45,1708,1048,37,928,416,1572,1296],[]),
(0xa1c1f02f020380038380e39df8,[0x44e501a97b100,0x40a709891b500,0x250e788c13a800,0x1d662912a43c60],[16427,24635,1720,1460,296,6,2,684,18,14,45,9,26,908,37,57,34],[]),
(0xa601f02c020387038380e39df8,[0x1d662152c43c60,0x148b79da3730c0,0x2548104ee33c00,0xd676910c338a0,0x2a7a5a863840,0xc8b615c67b4e0],[20539,20531,1208,34,1440,304,6,2,26,18,14,37,57,28695,21,29,45,24607,49,1536,1664,696],[]),
(0x7e05f0201c1c07038070e39df8,[0x1d062916c4bc60,0x30e62a1434bc80,0x19074a8a01b160,0x296941c2c13cc0,0x1483431c66bce0,0x1ccc1a12552c80,0x148331dc87b580],[24627,24623,1840,1068,30,26,2,6,38,18,14,312,33,21,1572,49,41,57,1436,1680],[]),
(0x198013c23c281c18c33c1860cde,[0x2c8e48ced31440,0x1d4e2142b03cc0,0x156431c6a4bdc0,0x869715846bd60,0x500399ae63d40,0x2871d8a6bcc0,0xd222158e6bd60,0x5003a98e6bcc0,0x18ee429602bc20],[20539,24623,24619,1708,26,2,18,10,29,21,1432,13,440,57,1328,1060,41,1184,940],[]),
(0x190193c23c281c19c03c1860cde,[0x1d462902b43dc0,0x2dc4194e933c40,0x15c410d493bd60,0x15cb208e932860,0x86972da563c80,0x214f004ed71980,0x1165188cf3b920,0x116e48cec31440,0x1cca5942e03c80],[24635,24623,24619,1708,26,18,680,10,2,1168,1076,21,164,1152,37,1432,45,13,440,1544,29,1800,1328,1824,1296,57],[]),
(0x1c00061d81c3c3319860c039df8,[0x44b7010a79d20,0x14ce60d2753480,0x106c2990f3b9a0,0x292e588c12bc00,0x80b7a121538e0],[16443,24623,824,22,1068,30,38,1336,14,6,2,1580,41,33,28683,9,17,53,1460,49],[])]

set_option maxRecDepth 9999 in
private def da_15_7 : Ds := [
(0x18018c3303198660c0c01e7bfc0,[0x18ee615485b480,0xc414a16f53800,0x148c31d2f439a0,0xc4e0a90f48160,0x10ae69d0a4b0c0,0x226bd2a43160],[20539,24631,1208,34,1460,42,26,2,18,10,37,672,45,176,57,1536,5,29,53,49,28703,1464,692,944,1560],[0x1ac7b96a4a0e62906208008603003]),
(0x140c061f81c303319860c039df8,[0x82b701477a500,0x20eb708811bc00,0x82b729093bc00,0x1c2524eb41420],[20539,20527,1592,1324,38,30,1072,22,14,6,2,540,41,33,28683,17,9,780,25,45],[]),
(0x10198c3303d98660c0c01e7b300,[0x285a8a323440,0xc414a16f53800,0xc415a92f43800,0x2504189812b800,0x1ccd7b16553880,0x10a67b107025a0,0x212029061131e0],[20487,2,24635,1664,1208,34,42,26,18,10,5,1460,21,45,37,53,1408,57],[0x1ac7b96a4a0e62906208008802033,0x1ae4adec39820520a418808202413]),
(0xc0c3e01e003000e0778f039df8,[0x21670894e4bc00,0x44e581a77b100,0x28e26b92122c00],[20539,20527,1720,1324,38,30,28707,22,14,6,2,308,57,9,564,53,33,28699,49,45,41,25],[]),
(0x8cc3e038003c00e0760c039df8,[0x20eb609414bc00,0x44b601c77b500,0x21871048b1bc00,0x10673158943540,0x106a41cc92b1e0],[20531,20515,30,24635,540,14,38,1336,22,33,6,2,17,312,9,816,28719,53,41,49,25],[]),
(0xb003e02600380e00f0f1e7bfc0,[0x86c585aa7b800,0xc4e505a07b160,0x86a7058b7b400,0x25846844651460],[16443,20531,1464,816,22,18,24631,45,1196,57,440,10,6,2,25,13,30,1064,24619],[]),
(0xce0271d81c1c3f1f8000001df8,[0x1d062916303d80,0x18e8088ab1bc00,0x4b7050a3bd20,0x8015250f3adc0,0x28e26b92122c00],[20515,30,26,24635,24623,696,18,14,33,38,32811,9,6,280,2,1700,21,53,41],[]),
(0x17826c1ec3060860343066331e,[0x566700ad23d80,0x1d283146b13c80,0x290970cad3bc40,0x31cd5846613c00,0x10ab798e142400,0x148e32d4141c00,0xd427b4ec425c0,0x2c08315c760480,0x1d0b4946612880,0x20ef508ae5a460,0xc4f5258773500],[24635,24631,24623,1332,18,10,2,24599,21,1080,804,796,432,1544,1688,640,1704,1204,1836,680,1440,144,45,904,25,412,1296],[]),
(0x3982c30cf078198c0c00618cde,[0x250a1956f08880,0x1cce28daf61040,0x54b6812e43d80,0x56a7012d43d80,0x16a7312d40820,0x31ae504eb33c00,0x290d584ac22400,0x1482424cf3a860,0x212a12de128c00,0x2b6b10e4a9e0],[24635,24631,24623,692,18,34,26,10,2,1296,440,37,21,180,1800,45,1792,1152,1416,13,1580,1664,944,1704,160,1836],[]),
(0x33c67818630c30180070e39df8,[0x14663a12c51160,0x316f3a026138a0,0x18e51916a62120,0x14cf1916a62120,0x4407b5895b940,0x398f0090d3ac20,0xcc44a90d395e0,0x18a81916f624e0,0x31c77ac0608900,0x2f6896963940,0x809705ab53d80,0x18657a14c490e0],[24627,46,24619,38,30,28707,22,14,6,2,812,25,804,49,41,292,1300,17,9,1556,53,1720,1844],[]),
(0xe3871c71c1f87e3f3871c0000,[0x31c35b4a923d40,0x254672d0c3bda0,0x31af1b96552480,0x20e91196153c00,0x296f325c76b100,0x20ef0196252420,0x2d2c7a8cd3a1c0,0x39897b46b21540,0x2546731033ada0,0x18e05a04a0bd20,0x292b019a8730e0,0x258a399c868d60,0x1927081425b100,0x10654b04e019a0,0xca07104d0bd80,0x148f00dc26b020,0x82f1810539880],[28731,54,50,42,38,28719,30,26,18,14,6,2,280,57,9,640,21,45,33,1060,1456,688,268],[0x6f73441018a462d4941c0780003f,0x1a520c410316f525c83980760004f,0x1a8398410316e7a92520c0720005f,0x1a20810733d4962dc520c072000cf,0x62081ee6b16a3148941c078001c7,0x1a20818b7a0e62906a4b8076003c1,0x1a20818b7148341ccf524072003c3,0x1a8399ea494831040c5b8072007c1,0x6f7358b525071040629007800fc0,0x1ac5bc410148341cca4b807601039,0x1ac5b841020e62906f5240720103b,0x1e9438e66948c1896102808a01249,0x1ac5bd073292e1040520c07601e40,0x1ac5b8a41bd491040839807201ec0,0x1af52507308202906c5b807203039,0x1af524a41b16e41cc208007203e40,0x6c5a9ee688204a0e629007807038,0x1a83998b78820525c520c07607208,0x1a520d8b708207a92839807207218,0x1a520dea4a0e662dc208007207608,0x6c5a928398a47b9a208007807e00]),
(0x1e00003cc307878033331e7b300,[0x10ae69828030e0,0x1ccd2910f4b980,0x148e504cf3b000,0x403629cf11160,0x148a3980c0b9a0,0x1cce61524435e0,0x118d094cf38140,0x10ae504e233000,0x10ac7b4070a8c0],[20539,24631,184,2,1204,34,26,10,18,5,640,21,45,49,1456,1708,41,53,1560],[0x16a7b9ac4a0e62906208008c03c00,0x1cf6b16a4a0e62906208008a04033]),
(0xc603f01c0003870070771c1df8,[0x1d461052c43c00,0x1cca6092143c00,0x14837b9885b520,0x25846844651460,0x106b715887b520],[20539,20531,1336,688,18,14,34,26,6,2,296,37,29,57,896,9,41,1176,28727,21,45],[]),
(0xf8014cc0cc07818f0c01e7b300,[0x1487429cf30160,0x2e5146612080,0x148e59c2f028c0,0x40e488af22060,0x21492056261400,0x212a7858558c00,0x154f2190e02ce0,0x290562c27024c0,0x29682918149800,0x28854a0e132c00],[20523,20515,24635,1576,1440,2,184,26,18,10,41,49,37,1196,45,33,952,5,29,53,1072,1068],[0x1287b9ac5a8e62906208008e01f00]),
(0x3f81fcfc1f87e00f0f1e00000,[0x8615b0c02bd40,0x18a4189213bc00,0x8232158052cc0,0x6129147608c0,0x314b189c16bc00,0x2d4c081c27b460],[24603,22,18,24591,10,6,2,54,46,42,28723,34,30,13,1832,49,37,25,57],[]),
(0x1e00031cce01f87ec7c771c0000,[0x820214e333dc0,0x8201b8e4618a0,0x148e1892143c00,0x80e094c43bc60,0xca40890f6b800,0x4e61caa184c0,0x148e6a00f10d20],[20539,24599,18,14,24587,6,2,26,28703,42,21,9,34,37,29],[]),
(0x1660401cce01f87ec7c771c0000,[0x1483089a043dc0,0x38a41052343c00,0x15c34104d08120,0x21a92156e53c60,0x38650810f49040,0x15c44a04d03c60,0x106e6a00512920,0x40e3886c299e0,0x148e1812243420],[24635,24631,1592,692,18,14,2,6,42,34,26,24587,21,9,29,37,28711,1680,53,1688,49,1840],[]),
(0xa198c3cc31f878000001e7b300,[0x10a67a58768500,0x2504188c12b800,0x4604a145589e0,0x14867b127405a0,0x10ac780c16a540],[20519,34,20503,18,20487,2,26,10,28703,21,5,37,28687,144,672,49,160,13,176,45,29,24627,41],[]),
(0xf81cc0dce5e0868c0c066001e,[0x40b2a5c8690c0,0x569301c57b500,0x26425a47aca0,0x14894194179c00,0x8ea68cae23d80,0x20a90808b53cc0,0x566025a47b900,0xc477308f2a9a0],[20503,18,24635,21,10,2,5,57,33,1316,180,400,25,1456],[]),
(0x44a21c2703001a72c135060e1e,[0x116c384a911800,0x29ac40d257b840,0x35cc40c224bd40,0x8ac40c8d7ad40,0xc486296e795a0,0x29599c76bc80,0x2959d866bc80,0x196f004a9410e0,0x526381cb7b480],[20539,20535,20531,24623,57,53,49,5,2,9,33,41,29,21,184,176,1316,1048,696],[]),
(0xc2a623040f0009fb04c8703ec0,[0xc4b4858e39800,0xc29599cc78040,0x184b48c817b000,0x2b48d027b8c0,0x52600dab7b840,0x14876a98e5bd00,0x30e4188a653d60,0x21ae2282703ca0,0x2958dc67a040],[20527,24635,2,49,5,684,9,1316,908,53,25,1192,1440,45,1204,1556,37,172,1200,1328,1408],[]),
(0x30a21c24730019123c0461b0de,[0x216d2846a13800,0xd6231d097b880,0x5c56816a7a180,0x21cd2846a7ac00,0xce9599a47b840,0x104958d467a0e0,0x86d220ea7ad20],[20539,20535,20527,53,33,57,45,17,29,2,25,21,13,172,41,5,532,552,1804,9,1676],[]),
(0x32221c24730013123c0461b0de,[0x4a86016d7b940,0xcee111a87a560,0xc48391ae7a560,0x116710dc97a0c0,0x2d5b98351500,0x106b489c743cc0,0x156f4008a33820,0x106b4990273ce0],[20539,20535,20527,812,1076,2,28679,53,57,1560,33,17,300,944,25,436,13,24599,9,45,5,1288,21,1676],[]),
(0x422a1c244f001a72cc05840f1c,[0x29ae10d257b100,0x48e01d0d7ad20,0x8ac40ccd7ad40,0xc486296e795a0,0x1d20091ab7b8c0,0x21cb50c22234a0,0x4e9591c66bc00,0x1c29591af700c0,0x520391ab7b8c0],[20539,20535,20515,24627,944,816,33,664,57,53,280,184,5,52,1,568,17,24623,29,1808,1420,25],[]),
(0x442a1c244f001a72cc05060f1c,[0x29ae10d257b100,0x150e10c8c7ad40,0x520311ab7b8e0,0xc456a96e7a180,0x39856a8c87a460,0x2d0509046181c0,0x1c0b484447b4c0],[20539,20535,20515,24627,944,284,33,568,57,53,656,5,180,25,52,824,1,49,17,24623,1664,41,1700,1808,1668,256],[]),
(0x4aa26325330009fb0038703ec0,[0x523301cb7b440,0x9660808943c60,0x2087309432bd60,0x409599c36bc40,0x14e47296d43d80,0x31ae2292703ca0,0x8663ad2408100,0x20e4189462bd60,0x31cd3942403d40,0x52d119cb60c00,0x148c7a96e3a1a0],[24635,24631,24627,2,24583,1408,28715,5,440,292,520,1680,908,684,1192,1536,1564,176,1428,944,1316,1160,820,1688,1312,25,172],[]),
(0x42aa53250f000e78c30e60321c,[0x1666944941020,0x15a40a5867b800,0x16121909788a0,0x1964004497a0a0,0x25a1291c67b000,0xd027296c33ce0,0x25a4095867b800,0x25a42858653800,0x406691055bd20,0x4a9591c06bcc0,0x298e11da84bc60,0x29cc40da24bce0,0xcb4944143c80],[24635,24631,24627,24623,1824,272,1028,1544,940,948,184,560,1556,804,780,25,1024,1176,1428,45],[]),
(0x8c1d10e0c1a1e608c0ce06331e,[0x588300e57a920,0x18a9081cc79100,0x408290e963cc0,0x2dae38caa23c40,0x5864014579d20,0x14864a1c15b400,0x24c8291e163800,0x58f324e552000],[24635,24631,24627,18,24599,10,2,1424,1200,156,928,1828,1816,21,896,5,1280,1072,1544,684,824,1832,1076,640,37,1572,41,33,432],[]),
(0x4a822c21b3000e78c23860031e,[0x526015ab7b880,0xcee408ad7ad40,0xce87096d79540,0x524680af33980,0x25073088128c00,0x2ca67906111c00],[20539,20535,20507,952,180,2,10,24591,5,1564,57,1176,49,13,21,648,25,17,544,24611,804,1812],[]),
(0x1c0c09807038008e98380ec1df8,[0x4464016e7b520,0x8294018e7b4c0,0x801719af5a120,0x356c3904a03c60,0x25846844651460],[20535,20531,20527,24635,1336,14,6,2,300,9,32787,21,45,57,940,1200,920,25,676,788,53,24615,1076,49],[])]

set_option maxRecDepth 9999 in
private def da_15_8 : Ds := [
(0xc0ae08c703800a6ac2c276421c,[0x158b50c2703840,0x4c9591cc43c00,0xcea595cc6bc40,0x21cd0a5443bcc0,0x304522d411bc00,0x34ea320491bdc0,0x18b490462bc20,0x20c93b40a091c0,0x1dcd2a90233c60,0x24816998e03d00,0x10c9581ac40820,0x16c310492bc20,0x35474b8461bd00,0x4c9581cc43c80],[24635,24631,24627,57,1,9,25,29,45,53,940,644,1672,256,1192,1432,1812,184,1328,1312,272,1572,564,796,32,1804],[]),
(0xc0e608c703800a6ac2c276401e,[0x2e218a87ad20,0x4893018e7ad00,0x35474b86613d00,0x21cd0994438120,0x190e205a93bc00,0xc4b51c8f634a0,0x38c93b42a03d00,0x250e219416bc00,0x21c6004e46bd20],[20499,24635,696,1680,148,2,10,436,5,1024,33,41,640,24619,25,57,37,1436,53,1328],[]),
(0x1c06008c703800a6ac2c276431e,[0x316568c2a03c40,0x2e490a67b100,0x112c305ab7a000,0x20ce490e17b400,0x2d856882701060,0x10c8081af4adc0,0x250f219416b800],[20535,20531,20527,24635,1336,10,2,172,53,45,5,640,41,33,1204,49,952,560,37,32783,25,29,928],[]),
(0x11306070703800a68c2c2664c1e,[0x4864816d7b100,0xdca58985790e0,0x48c325cf5a000,0x404699c863d20,0x24627198b28540,0x9cc38c855bd40],[20539,20531,20527,20499,24619,2,172,10,5,45,784,424,1432,17,1080,664,57,13,21,920,49,37,1200,33,29,948,1572,1536],[]),
(0x30c02b2862c00c1e0070638dd8,[0x5aa581827b920,0x5ae501627a580,0x304e504ed2bc00,0x44b501cd7b120,0x16d1388c49420],[20539,20535,20531,20527,1328,2,28679,49,41,812,33,296,1076,17,53,552,9,29,684,57,5,912,25,45,21,1080],[]),
(0x1c0184c083260078f0cc0618cde,[0x10a33996e7b040,0x18e51898e7b480,0xc4e399247b4a0,0x298d404e933c00,0x10c4a88d5b820,0x867215ae7acc0],[20535,20531,20527,24635,1336,26,936,45,18,10,2,49,428,21,29,1552,688,1160,53,32775],[]),
(0x56601c862c00f1e0070638dd8,[0x18a81918d7ace0,0x11a3321277b8a0,0x10cd28dc87ace0,0x1883435677b8a0,0x98f004a93ad40,0x25627006a79020,0x1d0d315437b080,0x31ca5810279820,0x28e26b92122c00,0x1888195e772da0],[20539,20531,20527,24631,1332,2,32775,49,45,1204,57,25,816,53,29,556,13,17,1072,904,33,24587,21,428,1432,1824],[]),
(0x30a01b287260211c023461c0de,[0x5ab501c57b120,0x4a96016d7b940,0x31c7080ca415a0,0x5aa581857b920,0x398f41c032b4c0,0xae5056d7a580,0x4aa7012d7ad80,0x8875bd4332500],[20539,20535,20527,20523,440,2,28679,57,45,1068,33,680,13,21,948,17,53,788,5,37,41,25,556,9,952,824,300],[]),
(0x1248018e84e60207c02c586431e,[0xcab509cd7b120,0xd2d2896c7b940,0xcaa5a58d7b840,0x40b3212f2b880,0x106584e523dc0,0x25846844651460,0x5cb321242bc00],[20539,20527,20519,20503,24631,2,148,10,5,21,824,37,1304,53,1068,57,556,1568,41,13,1192,28687,49,33,164],[]),
(0x4981982b82063010c032698f1e,[0xdca389857b4c0,0xdc7509a57b0c0,0x48d5016e7a580,0x90a68cce29d80,0x314e2046d13c00,0xdc7608c87a9a0],[20539,20535,20523,1460,424,10,2,172,13,41,53,648,57,532,5,952,29,1692,33,1040,49,17,1072,684],[]),
(0x4a62a0e90e182873080e00331e,[0x8684ad8069cc0,0x31aa2146f121c0,0x10a8081a6639e0,0x31a871060128a0,0x10ae3058952000,0x21e6290401b020,0x21a67888b2b060,0xc4a5a5af618e0,0x2b419243bca0],[20515,20507,24635,1208,1316,2,160,18,10,13,408,33,5,29,21,41,57,53,664,49,1296,680,784],[]),
(0x98c526201d4c40e6087c0ffc00,[0x829381a47b860,0x10670894063d20,0x2dcd518480bca0,0x10e950c4808180,0x3148390c92bc60,0x21ec599251b540],[24635,24631,24623,22,14,24595,6,2,1292,1204,1060,1832,17,952,9,57,300,53,1324,1412,268,1696,28723,37,816],[]),
(0x458055203f80078c3831940cc0,[0x5ae380667ad40,0x5c2680cb7a860,0x166685ca10ce0,0x4cb5004d7b8e0,0x148958d0d609e0],[20539,20535,20507,1204,1432,2,24583,53,13,37,1592,21,256,5,9,440,24607,57,33,1036,25,45,17,692],[]),
(0x2a870303c181c06f0a0061b31e,[0xd8a709077a560,0xd6c329c879c40,0x250c6846e13c00,0x96660ce87b940,0x96c329c801c60],[20539,20515,1464,1696,1580,2,28679,10,33,13,820,24591,45,57,1328,41,640,49,37,1576,1700,1692,1688,912],[]),
(0xa604f0003de661803036183fc0,[0x86141dc66a400,0xc474240f0b8c0,0xc460052f438e0,0x8676852643800,0xc4e3a02f01920,0x86e0810b49da0,0x3dcd188a122400,0x29ec6acc4384a0],[20539,24631,24619,1208,34,26,18,10,2,168,5,37,21,1304,41,29,49,53,1672,57,1456,1296],[0x14f62d286b8e6080a41880820610c]),
(0xa9843c080c79986cccc000331e,[0x148c09d0f500c0,0x212d2814f59020,0x10a8399414b000,0x2149291616b000,0x148c4a0cf38540,0x14803990f4b020,0x256a4e833880,0x14893994143000,0x3dae4246112c00,0x2d4d7890e4b060,0x15e96100a09d00,0xc4c73d67534c0],[24635,24631,24627,1208,26,18,10,2,180,21,432,5,1288,1664,37,57,41,1672,33,13,1560,1836,53,1296,1464,1456],[0xa463dae52d28188e608008e01530,0xaf711ac5a928080e618808e06203]),
(0x9987c0003c19866c0c01e7b300,[0x861525c06ad00,0xc4e0056f521a0,0x250f10d6162800,0x212f52ca223060,0x2d414461a480,0x212029061131e0],[20519,34,24635,672,18,42,1464,26,10,2,37,21,144,45,13,29,5,53,436,57,1440,184,1672],[]),
(0xae0730003d81c06cc0c6183fc0,[0xc460056f538e0,0x28734e430920,0x1cc30814f5a040,0x1cca10d0f60160,0x1cc81898152c00,0x40d10d0f49dc0,0x1489531cf6ad00,0x1d461898142c00,0x212d6140a0bc80,0x25a87902c038a0],[20515,24635,1464,1696,160,2,26,10,18,33,684,5,29,13,41,1288,436,424,45,1024,692,1200,1572,1672],[]),
(0x55025420ce061e05cac061801e,[0x525401a47a960,0xcec209ae794c0,0xcc77088d2bd80,0x9cd30c0751180,0xce4608ae7b4c0,0x29cd4046913c00],[20539,20535,20503,1172,824,2,180,10,5,408,21,37,29,520,13,53,948,1040,45,33,49,25,148,1808,184,692],[]),
(0x1019cf0003c67f860c0c6183300,[0x25047858059ca0,0x1cc8189814b800,0x15696918142800,0x1cc1625e81b800],[20519,34,20487,2,24635,640,18,26,10,21,440,5,37,49,1152,45,53,1560,29,57,944,41,13,1208,1460],[]),
(0x530154c0e985800c0c1252680,[0x188542447601e0,0x28a240580235e0,0x2c06089c748de0,0x288c4384d281e0,0x2dc66bc0748d80,0x25846844651460,0x1d286bcc522c20,0x2c2913da638c00],[20539,20535,20531,20527,20523,1196,45,296,37,29,49,904,53,57,17,776,9,41,40,25,1,512,33,5,20515,21,20503,28687,20487,928,800,540],[]),
(0xb40154c0e985800c041e11e80,[0x28612b448031e0,0x16e189ea49820,0x2dc13b44f03120,0x30445bd4770cc0,0xcae6b08040540,0x6a589ee41820,0x3c802a5c651d00,0x3cc91808128960],[20539,20535,20531,20527,20523,1196,45,804,37,25,1,24,13,33,432,41,53,49,1048,21,5,57,160,17,9,24607,29,24599,20499],[]),
(0xd08550c3281d80300039408de,[0x2c69209a6795c0,0x302a381e5719a0,0x8861b9097a960,0x38644ade653440,0x34e50816a7a580,0x25846844651460,0x2d41d8f51920],[20539,20535,20531,20527,20523,1196,45,37,688,33,25,824,21,29,436,9,53,57,24,49,13,41,1036,544,5,24607,17,1,24587,24583],[]),
(0x2a85302c001e0583323671801e,[0xd8e208ed798a0,0x15ae2046c13c00,0xd2e31dac2a040,0x90438dec6a4c0,0x88c68cce7a0a0,0x9c960de6694e0],[20539,20535,20531,1460,432,10,2,13,172,49,520,952,57,37,25,812,28695,45,1192,41,53,21,5,1296,17,33,1820],[]),
(0x29850320c1e05803c0c0618cde,[0x14833994f5a040,0x1d8e4186d13d20,0x30ce4246111c00,0x25a8704ec33c00,0x1cc82bd8d48c80,0x18e47a06d130a0],[20539,20535,20531,1460,1072,2,28679,26,29,928,49,18,57,33,10,13,24599,21,1560,37,952,1800],[]),
(0x1c201280e030c2806007b039df8,[0x449381ae7ad40,0x106c729af324a0,0x10a860dcd7a8c0,0xcae6b08040540,0x8013b98f5a920,0x31ea588802b420],[20539,20535,696,1204,1556,14,24595,6,2,9,308,17,53,49,1060,1328,57,37,33,29,41,312],[]),
(0x14c0950c330187820334f58000,[0x4ad7006a78980,0x15c2605647b400,0x40928d447b440,0x10a1189897ac00,0x28e26b92122c00,0xad10d8f71020],[20539,20535,20531,20527,20499,2,20487,45,5,1280,57,9,300,33,13,53,1076,17,416,29,49,24615,24607,1428,21,1460,1692,1816],[]),
(0x607bc30f306018003036183fc0,[0xc4a4242f01960,0xc4a399614a000,0x2c086284518480,0x250e188862ace0],[20527,42,20519,34,24607,26,18,680,45,29,10,2,37,5,152,21,928,49,1440,13,168,57,692,1192],[]),
(0x33015580ce1a18f0301842680,[0x39285b40c7a860,0x18a409d8013d40,0x1c04099c57a140,0x246d121cf58020,0x28e26b92122c00,0x34687b9270ad80,0x182501c447a140,0xd285b80c13da0],[20539,20535,20531,20523,1072,1448,49,33,928,9,300,5,29,1,136,41,568,57,53,25,8,896,816,1160,37,1820],[])]

set_option maxRecDepth 9999 in
private def da_15_9 : Ds := [
(0x1150854f0321918000f6181680,[0x180111d437b920,0x18e3009a97b820,0x30622ac24035e0,0x18e2185c07b520,0x25846844651460,0x25e71010131060],[20539,20535,20531,20523,20519,1060,57,53,676,49,41,548,25,5,9,800,37,148,29,1,13,272,940,24623,33,20495],[]),
(0x2a0700030d86460c3831863fc0,[0x11c5125683b1a0,0x352e10ca1221e0,0x18eb004af23540,0x392d188a123000,0xc4a4a02f03580,0x11cb69d867a4a0],[16443,16439,24627,948,820,440,10,18,13,668,21,2,5,29,57,800,53,936,41,696,1076],[]),
(0x607b3c3cc000000c3c31863fc0,[0x28cb2902901d00,0x40352d8f69840,0xc4d0812f42d80,0x10ab31d004b940,0x148a3990f4b960],[16431,42,24615,34,24607,26,37,29,13,10,5,18,2,428,1844,1416,1840],[]),
(0x10a870003c181e18f0a0061b31e,[0x86d624e033900,0x2ce65146f13880,0x148a780ee5b420,0x1ccb7888e2b460,0x1d667894d23860,0x250d6044e1bc00,0x15447856d33800,0x28a459c2f038c0,0x40c2a90f491c0,0x350f004451a480,0x1da6708ab22460,0x15ca11c2603560,0x3485404c93bc00,0x39895006513c20],[20539,20535,24627,948,692,2,10,24591,13,5,57,29,148,53,21,45,17,41,25,952,556,1424,436,1304,440,800,1456,808,1820],[]),
(0xa860c130181e18f0a0061b31e,[0xda8708cc79d20,0x25cd60d4802c40,0x1dcb689462bc60,0x2923dcc69500],[16443,20535,20531,1332,432,10,2,168,13,5,41,53,24623,29,28711,49,184,33,25,800,37],[]),
(0xa1e00d30186660c3801863fc0,[0x15cc6916879d20,0x25ae40cac23c40,0x310f10c802a420,0x3128188a123800,0x1d4b6bc05099c0],[20539,20535,20531,1332,688,18,10,2,21,424,53,13,5,29,136,57,49,1024,33,41,1464,37,896,1836,28711,45,952],[]),
(0xaa60310c1e01863323794001e,[0x5a4700cb79ca0,0x5cc68166794e0,0x38ad1a8090ade0,0x1cc68466594e0,0x30cf4a00309c40,0x15cb685441bc00],[20539,20535,20531,1332,176,2,53,1192,17,512,41,5,33,1040,9,440,784,21,280,57,37,1700,1580,45,29,1072,1832],[]),
(0x2a860c130181c18f0a0061b31e,[0xdcb689867a4e0,0x50a601a57a480,0x10c5052513480,0x585401ca7a480,0x25a87046c13c00,0x212d78c2603040,0xda67090b7a4e0],[20539,20535,20531,1332,432,10,2,168,13,49,1064,1464,25,17,1580,5,29,21,37,952,184],[]),
(0x680600d031185800f0f679b300,[0x10aa705026b000,0x18e34b9627b1a0,0x35ea4a04519c80,0x39e710d8d480c0],[16443,20535,20531,1332,952,26,680,18,29,2,49,5,176,21,10,13,24591,53,37,45,33,696,440],[]),
(0x618600d03060600c3c31863fc0,[0x86b6a42453900,0x18ec6940872880,0x250b2146c135e0,0x29ed31c64104a0,0xc4e4240f0ada0],[20539,20535,20531,1332,1208,34,26,18,10,2,424,49,37,57,13,21,944,5,29,45,948,1536],[]),
(0x3a03c00b306601e30b0061bfc0,[0x344e31c0508c80,0x4086896f63860,0xd213890e019e0,0x39ac188a121c00,0x40c4a1cf68960,0x250f10d67500c0,0x39af10c8129c00,0xc41425af71800],[20539,20535,24627,24623,820,2,18,10,408,13,21,5,180,45,37,41,1048,33,49,1180,952,1444,25,440,1568,53,1836],[]),
(0x5283c0083c0786680cc671b300,[0xdcd51c2603c40,0x5ae2146813c00,0x9c3280e953420,0x9cd50c2603ce0,0x40f2906813520,0xdae31c2a03c40,0x148d401ee62420,0x227b88d49460],[20539,20535,20519,1592,420,10,2,24583,49,57,53,1316,692,37,33,25,21,45,13,5,29,1680,41,1588],[]),
(0x4660f30c3d987e00000061bfc0,[0x24c8188a121c00,0xc48004cf3ad20,0x2124189c6284e0,0x869504e832c00,0xc4b080cf3a140,0xc224a146581e0,0x2c4f028ed30c20],[20519,34,24635,24623,940,26,18,10,2,184,5,29,57,21,41,1824,37,160,53,13,45],[0x18f7354b4a0a43982018808e04303]),
(0x29b80c8f01e260c0cc670001e,[0xda4708c979ca0,0x2d4c484e833c00,0xdcd508a67a4e0,0x4083312f2a960,0x24627198b28540,0xdca689e6494e0,0x1eb284c851120],[20539,20523,20519,20507,1080,2,152,57,10,5,408,13,37,41,25,33,1696,49,53,1588,1444,29,1812,28703,784,1836,24599,1832],[]),
(0x5a0380c8f01e21880b01e78cc0,[0x52852c6c13c00,0x10a7188cd525c0,0x386f23407088a0,0x1285046c13d60,0x15ae31c4a1bc80,0x29e9398040aca0,0x3d235a0a121800],[20539,20523,20519,1592,1712,2,168,18,10,41,37,676,21,49,5,25,24591,33,45,29,13,28703,57,1588,1280],[]),
(0x1a82f008f01e666000c671801e,[0x24ae4046b11000,0x40d5b0af221c0,0x10ad4006f12420,0xa14a1ab711e0,0x15a20906973c00,0x2b2258873ca0,0x18ea42c4f1a580,0x10ad4004c1a420],[20539,20519,57,37,10,2,13,5,45,29,49,25,33,21,53,41,928,184,1588,1836,420,1812,784,1180,1160,440,1792,816,164,1152],[]),
(0x1a62c30bc07878600301800cde,[0x24c30208b29c40,0x148610daf3a920,0x40b6b92f41d80,0x1cc9004af23500,0x10aa489ab71860,0x40969d667b900,0x2d5b0ce3a140],[20519,20507,24635,1464,1688,2,18,10,420,5,13,21,184,25,57,49,53,164,29,41,33,676,1544,45,152,1588,432,776],[]),
(0x5282c30b0c41e6600c0610331e,[0x4a9681067b880,0x18e96846413c00,0xd6a408ce7a580,0x86a4ad87720c0,0xc4a430cf3adc0],[20539,20519,20515,20507,696,2,24583,10,5,13,408,57,33,25,49,1688,17,1588,37,932,1428,29,45,1824,160],[]),
(0x1560503210c980e6334f1e03300,[0x19ab204e249400,0x196908daf38040,0x40e5888f29860,0x40e6944f19880,0x86e4a82f02d80,0x34c70916f480a0,0x10ae3a02f03580],[20507,24635,1176,1700,18,24599,10,2,408,37,29,28707,13,21,25,45,53,776,5,804,1336,796,432,664,57,688,1544],[0xe67b9ac5a9282906208009002ac0]),
(0x186604ce40e7821ecfc00003300,[0x1cc40058f508a0,0x1cc4189412b000,0x4053990f70c80],[20511,26,20503,18,20487,2,10,24591,21,29,5,640,912,41,896,13,37,57,53,144,33,49,664],[]),
(0x18818331832c6087b0400783fc0,[0x86871c0409940,0x40848d8f69840,0x2d8d304a923c00,0xcc93882a021c0,0xc4a3250f381c0,0xc96046d13d60,0xc48484ef51800,0x20ea6106d13ca0,0x1d487946c13880,0x3dc7498832ac40,0x8683014c3a420],[20515,24635,1464,416,10,18,684,2,13,5,53,25,49,816,45,57,37,1316,1332,944],[]),
(0x11e040f070f66266330c618001e,[0x10ae4046b13c00,0x40872da43bca0,0x148e42d8113c00,0x18ef4a82203460,0x1da67a4030a140,0xd427b0c53a5c0,0x408534872acc0,0x350f31d6a08120,0x286f3998d70920,0x202f69c89280c0,0x86f730c53a880,0x38af6080a09060],[24635,24611,1336,672,18,26,10,2,400,1704,21,29,13,904,896,408,1460,1792,1040,5,1060,152,1580,1800,1456],[]),
(0x107c301ff001c0703f3f0e38000,[0x1483088ec33c00,0x106a608e131400,0x4402b1c353c80,0x1483608e133c00,0x18ef424ab23540,0x2d4f42426138e0,0x1cc82b5434bc80,0x1ccd5a46f2a900,0x2d4e3a00f09920],[24623,42,24607,26,34,18,14,24599,6,2,24587,21,45,9,29,664,1408,1840,908,57,53,1432],[]),
(0x4c6463210e1809e3f436780000,[0x148e1894162000,0x148c189cf50100,0x2510daf71880,0x40232c8f2b460,0x40d2916f30dc0,0x864300a143d60,0x4607916d308a0,0x158f1894172080],[20503,18,20495,10,24635,13,21,648,33,5,45,408,2,432,1544,672,57,49,1040],[]),
(0x180a030cc0ca7d664cb01983200,[0x1dc1594c403120,0x5c901d04798a0,0x24724477a0a0,0xcc2721817a800,0x152471da17ac00,0x4c83806913dc0,0x14e962dcd0bc80,0x2e214c743d20,0xc41521ee034c0,0x8666a82f02180],[20539,20487,2,24631,1588,5,33,53,17,9,29,272,816,1464,57,1700,1184],[]),
(0xc3981ca7eb39316018c0c6000,[0x190a6942e10180,0x19050098f6a820,0x28c50898073d00,0x18aa6b04f0a1c0,0x4024188a4bca0,0x40221d4f32460,0x14c87302d029e0],[20491,6,2,24635,1720,9,57,53,22,768,25,14,512,37,41,1812,49,272],[]),
(0x703d8e071cfc381c0000001df8,[0x10a341d4e63cc0,0x25073088128c00,0x20c7081cf23440,0x20e66bc6123840,0x14837b1093b940],[20515,30,26,24619,38,24599,18,14,6,2,21,24587,9,33,1036,284,53,1720],[0x16f7358a4a0e629062080092061c0]),
(0x1c0510150c26060053ac2760f0c,[0x216c201266b820,0x56c220667b400,0x25ab38d027b0a0,0x2d826a4057a060,0x4c06a14b79180,0x58d020647acc0,0x20c4605cb781a0,0x56d020667b080,0x4046214d79960,0xc456254d79d60],[20535,20531,20527,24635,53,49,45,13,5,33,9,1,17,29,140,388,1824],[]),
(0x60560150c06060053ac2760f0c,[0x28011308333960,0x1daa494c27b860,0x114b304a87b400,0x98e1a4057ace0,0x152d10dea72ce0,0x19cc220e17b400,0xc4a49d6d7b0a0],[20539,20535,20531,1332,1448,49,45,41,57,53,21,17,9,1,29,25,37,33,13,5,1196,432,1700],[]),
(0x60c309708c6060053ac276411c,[0x31a3724827a0e0,0x40e218ad7a900,0x20247196c781a0,0x244371d6d79580,0x144e52d2138c00,0x14475a9cf48060,0x20816180e5bda0,0x8a371d4c5bd20,0x18247214c781a0,0x31ae1a4c2790e0,0x2d45204481bc00],[20539,24579,24631,436,184,524,696,1552,304,37,45,41,24623,17,148,1668,936,1440,5,1],[])]

set_option maxRecDepth 9999 in
private def da_15_10 : Ds := [
(0x1a85140a82706000c83181cf1e,[0x5ca580e47b580,0x9cb28d887a9a0,0xd86709e542d40,0x25846844651460,0x35212bd6e020e0],[20539,20535,20531,948,1072,2,24583,10,13,53,5,1280,41,25,29,24591,21,49,57,544,17,37,696,816,1464,428,1196,424,804,1592,952,1300],[]),
(0x14c08b10b24c6004087c038dd8,[0x56c101a77b920,0x589700e27b560,0x5ca634477ac00,0x28e26b92122c00,0x398f4182503560,0x18e485a279d60,0x150f1996a4b880],[20539,20535,20531,20527,20523,2,24583,57,680,33,49,37,1196,5,17,948,29,45,1080,808,53,41,21,560,24587,25,1680],[]),
(0xc2088c50b24c6004887c030998,[0x9c951ca078c20,0xe26254b79020,0x24ec105eb23800,0x28e26b92122c00,0xd46715a878880],[20539,20535,20523,20519,820,184,37,932,57,17,29,1,24,9,640,21,1588,276,41,560,13,5,24623,49,53,25,1808],[]),
(0x4160a512b24860048a3811c0de,[0x4ad4814c79d60,0x52b700ad79d80,0x358b5050533800,0x1d457046913c00,0x52c281ed71d60,0x35eb5010533820],[20539,20535,20527,1336,1196,2,24583,57,41,808,53,548,13,25,45,5,692,1552,37,1060,9,29,21,824,560,1080],[]),
(0x17000543c0019998f0a0061b31e,[0xceb719a87b040,0x4ae501887b480,0xd666890c7a4e0,0x48c501cd7a0a0,0xceb709a84b0c0,0x19cc1888f2a0e0],[20539,20535,1080,1588,948,2,160,10,53,24591,49,13,29,1436,184,812,176,1152,21,25,33,41,57],[]),
(0x1948058308061e1843831863fc0,[0x9ac58c2803920,0xc4c0050f4b9a0,0x9ac58c2803d20,0x1d8d3052a23c00,0x86e4ac2503500,0x86e4ac0f0b500,0x28e1299ae011e0,0x28ce2140b09de0,0x5ac5006613ce0],[20535,20531,24635,564,10,2,17,53,49,33,25,37,29,13,5,57,41,800,1072,1324,1460,1560,45,1704,156,1536],[0xa47b9ac5a9283986208009403290]),
(0x18180b0e330199e63cfc000001e,[0x1cc50044f1b880,0x1cce2882f49060,0x1847291c158c00,0xc4b399af515c0,0x1cce2906158800,0x86d72ca821940],[20539,20511,26,24623,24615,18,24599,10,2,57,13,5,24591,29,24583,37,53,184,45,21,33,440],[0x10e6bd8b524e60806229009004ac0]),
(0x114835030c041c18233359e001e,[0xd2d589857a080,0x54e380ac790c0,0x4ea6008e2b4c0,0xd69709ec21500,0x4ed5118533c00,0x310978ccd3b840],[20539,20531,20499,1424,176,2,10,24591,5,49,13,57,17,1168,29,912,33,804,696,45,25,1064,812,928,1300],[]),
(0x2b803cccf01f81ec3831860000,[0xc49291cf68100,0x1cc15b0ae22800,0xc4e2852f69000,0x15041894132400,0x140410ce830520,0x406111e560ce0,0x14820810f49860,0xc4e4240f091a0,0x1486189413a000,0x2673c8c28ce0],[20503,18,24635,1296,1464,10,24591,2,41,21,136,37,1168,13,45,33,53,25,57,5,676,680,1588,1712,912,668],[0x62635697290f290e608009000570,0x1cf5a4c76a98829062080094006b0]),
(0x114845030307860660b0061b31e,[0x52d601657a080,0xd6a489c77a1a0,0x34ea48cab23c40,0x1185484ed33c00,0x21cf0804932d80,0x96668d0772540],[20539,20535,1592,436,10,2,24583,13,57,5,776,53,1048,692,1324,29,932,41,20519,21,1832,37,1336,536,24623,1564,49,45,1200],[]),
(0x222c543800199100f0f6713300,[0x110a6152033820,0x212b229cf394c0,0x4022a98f191a0,0xc47031af584c0,0x1d691b4cf409c0],[20539,20535,20531,1332,440,1064,49,52,25,41,768,33,57,692,17,53,29,1,9,184,37,13,5,45,21,1568,1684,784,1796,1692,1804],[]),
(0x1158403f0c061e1843b319e0000,[0xc4e2916142400,0xc450056f4b880,0x4072918f30940,0x8697918540560,0x148048c2253d60,0xc4c78520415c0],[20503,18,20495,10,20487,2,24635,21,13,5,29,640,144,41,400,37,57,25,53],[]),
(0x15805c00fc79e7843831860000,[0x1480188cf3a020,0xc4e291616a000,0xc4e0050f591a0,0xdae4882803d60],[20539,20535,20495,10,20487,2,18,24599,57,13,5,53,21,37,384,45,1792,1664,41,1672,29,440,184,436,180,1800],[]),
(0x250851515207e003c8239408c0,[0x302e3a46b781a0,0xc8a409a07b8a0,0x2a49c6f130c0,0x150400d6a7b040,0x24627198b28540],[20539,20535,20531,20515,1332,808,33,25,692,1,20,21,49,13,152,57,5,53,432,9,1432,260,41,17,45,24615,1804],[]),
(0x2b80bc61f039316018c044000,[0x448028e57a4c0,0x82918144794e0,0x464048579d40,0x405508687a4c0,0x24627198b28540],[20523,20519,20515,1572,560,2,6,288,9,900,1436,17,428,13,21,1832,25,696,772],[]),
(0x9209054650b878012035060e1c,[0x2468634467aca0,0xdcd115697a900,0x28e26b92122c00,0x15061a48c789a0,0x9c41a8ef42ca0,0xc497140d5a900,0x35c72a16908de0,0x904194ea7a5c0],[20539,20535,20527,20519,184,676,57,276,21,37,9,940,45,29,1300,53,552,41,8,49,13,33,1836,17,1708,1844,688,680],[]),
(0xa18481442b0520b30c02760f0c,[0x390b0b44600de0,0x1d2c188c5539e0,0x2d02215cc035e0,0x346a404e42b9e0,0x18244bdac53800,0x386113da041d20,0x25846844651460,0x180b0b98d225e0,0x3cc43a82502580],[20539,20535,20527,20511,20507,24627,25,29,45,24619,57,53,24615,49,24611,33,41,13,1,37,288,21,9,17,5,24599,24595,24591,1720,1844,1836,1436,1816,24583,1464,1460,1708,796,1688,952,948,1456,940,1704,1432,1684,1800,1796],[0x1ee6b16a4a0e629062080096068c0])]

set_option maxRecDepth 9999 in
private def da_16_0 : Ds := [
(0x1fe07f83fc3fc7f9feffff0000000,[0x2d2a7b82d02180,0xc223992540080],[58,54,50,46,42,38,34,36927,26,22,18,14,10,6,2,61,36895,29],[0x20e6290620820f7358b524000000ff,0x41ac5a9283bcc520c4103800200101,0x40c520c4103d8b5250773400400103,0x40c520c4103d6a4a0ee6b000600107,0x40c520c4103dcd62d4941c0080010f,0x3cc520c41041cd62d4941c0060011f,0x3cc520c41041cd62d4941c0040013f,0x3dac5a9283c1c6290620800020017f,0x418b52507734c520c4103c00400301,0x416a4a0e67b8a4188206b000a00303,0x40a4188207b94941ccd62c00c00307,0x416a4a0ee6b0c520c4103c00600701,0x414941ccd62ca4188207b800c00703,0x4128398af734831040c5a800e00707,0x41cd62d4941cc520c4103c00800f01,0x3dcd62d4941cc520c4104000601f01,0x3dcd62d4941cc520c4104000403f01,0x3dc629062081ac5a9283c000207f01,0x220f7358b524e6290620800000ff00]),
(0xc00003ffe001fc3f8fe7f7ffe00000,[0x14460048f83460,0x40f69843390a0],[12351,32823,1596,46,42,38,34,30,1720,22,18,14,10,6,2,25],[]),
(0xe00001fbf03f001f87e3f3f7ff8000,[0x10ad0806c83c40,0xc222b5ec31000,0x4656360279000],[16447,32827,700,18,14,10,6,2,1844,32823,50,36911,42,38,34,30,26,21],[0x3e0e6b16a4a0e62906208000a0803f]),
(0xf0003e000fc0fc1f87e3f3f7ff8000,[0x21aa31d8f82d20,0x29093adec819a0,0x20c7629ed02560],[20543,28731,1340,38,34,30,26,50,46,1720,1836,36887,18,14,10,6,2,41,53],[0x3e0e6b16a4a0e62906208000c087c0]),
(0x8781e0000fc0fc1f87e3f3f7ff8000,[0x20e9634d072960,0x20e66b1cb02540,0x1d095b5cc81940,0x298d49de882cc0,0x296c31de968100],[24639,24635,1724,50,46,42,34,30,26,1208,61,18,14,10,6,2,53,1960,36887],[]),
(0xe0007c001fc1fc3f8fe7f7ffe00000,[0x18451808183dc0,0x402339e3390a0],[16447,28731,1468,42,38,34,30,50,1840,1720,2,6,10,14,18,22,25],[]),
(0xf00001f80fdf03e007e3f3f7ff8000,[0x10a31018182de0,0x4650088c83d60,0xc222b1e031160],[20543,28723,46,1836,54,700,18,14,10,6,2,57,36907,38,34,21,30,26,1588],[]),
(0xf80000f807cf81f07c01f1f3effc00,[0xd641018f82820,0x1062531eb80400,0x8205b1ea28c80],[24639,28731,54,1588,46,42,34,30,26,22,14,10,6,2,1212,17,1836,32787,61,49],[0x3e0e6b16a4a0e62906208000e0801f]),
(0xf0003c001fc1fc3f8fe7f7ffe00000,[0x18451808183dc0,0x146e0988283c00,0x18e51396861000],[20543,24635,1340,38,34,30,46,50,1720,22,18,14,10,6,2,25,32795],[]),
(0xf8001e00f000fc1f87e3f3f7ff8000,[0x2d8a4a1c66c0e0,0x106f688a183800,0x148e789a180c00,0x18e51396861000],[24639,24635,54,1588,46,42,34,30,26,1212,57,18,14,10,700,6,1832,2],[]),
(0xfc0000f807c07cf03c1e01f3effc00,[0x39ac41d66540a0,0xc444a9e080560,0x10404ac2a7c060,0x18e51396861000],[24623,42,38,28735,1828,54,50,30,26,22,1084,45,14,10,6,2,1456,32787,17],[]),
(0xc780e0070000fc1f87e3f3f7ff8000,[0x106f688a183800,0x148e789a180c00,0x18e51396861000],[20539,54,28735,1204,34,30,26,46,42,18,14,10,6,2,700,36915,21],[]),
(0x1fc070fb87f87c00000001f3effc00,[0x20e6735654c180,0x10434a9eb80020,0xc8112c0a7a600,0x18e51396861000],[20527,42,38,28707,30,26,22,54,50,36923,1968,14,10,6,2,33,1852,32787,17],[]),
(0x3f80c1fe0fc0000007e3f3f7ff8000,[0x20e97357061940,0x24e64298e5c1a0,0x146f5888183000,0x44c7816530c80],[16435,46,32831,1324,38,34,30,26,54,1972,1852,684,18,14,10,6],[]),
(0x3fe0ff87fc7fcffbffff000000000,[0x20e6208a180c00,0x412906849cc0],[32803,30,26,22,18,14,10,6,2,41023,58,54,50,46,42,38,33],[0x41ee6b16a4a0e629062080000001ff]),
(0x607ffe000000001f87e3f3f7ff8000,[0x2d2f6a147830c0,0x1d2c799a802d40,0x146e6088183400,0x2566831487b4e0],[12343,50,32815,42,38,34,30,26,18,14,10,6,2,688,36927,45,1976],[]),
(0x9801800107ef800ffc01f1f3effc00,[0x1d0d2996f83920,0x86e6048a83c00,0x48a1898e83c00,0x19c549c0b0bd00,0x18ad7260b79d00],[16447,16443,32823,568,14,10,6,2,34,30,26,22,1212,1324,32815,1208],[]),
(0x9c018001f8207cf003e1f1f3effc00,[0x1d8a2990e83d20,0x8040bd7073460,0x11606886f74020,0x18e51396861000,0x214629d2f83980],[16443,20543,28719,1084,30,26,22,38,14,10,6,2,568,1596,33,572,32811,1336],[]),
(0x91c18001f8207f8003e1f1f3effc00,[0x18a7525d05a180,0x88f58460839a0,0xc8b101a183dc0,0x18e51396861000,0x292881587799c0],[16443,24639,24623,1340,38,34,26,22,940,568,14,10,6,32819,32823,1336,32771],[]),
(0x93c18001f8207f0003e1f1f3effc00,[0x106f709a182c00,0x10611016d839e0,0x86e6848b83c00,0x306743c0d090c0],[16443,20527,28735,1340,38,1708,1588,568,14,10,6,2,32803,17,30,26],[]),
(0x903f800107ef82007c01f1f3effc00,[0x21a932dee814e0,0x212b799c7815a0,0x114270d8b80020,0x2e6088a5c060,0x1cae799680b520,0x88b5002374180],[16443,16431,32831,1340,1708,1588,1208,34,30,26,22,49,32787,14,6,32779],[]),
(0x9e018000c3f3c00781ef0f01e7bfc0,[0x18eb291aa83dc0,0x1ca65a9e4835c0,0x9890046e83d00,0x18e51396861000,0x5230090f83980],[16443,24639,28719,42,1192,34,26,22,18,952,1588,1724,32783,10,6,32771],[]),
(0x1c01c00178087c0f83fe01f3effc00,[0x1d0a7956e830c0,0x462039af82480,0xdc20048d83d20,0x18e51396861000],[16447,16443,28727,1336,1192,1596,1084,30,26,22,1708,37,1460,32787,10,6,2,32783],[]),
(0xa60160043c003d87e1ef0f01e7bfc0,[0x1d662914e83d80,0x1cc5229cf83160,0x869005ae83d00,0x82e4a1e323400],[20543,20539,28727,952,26,22,18,42,1460,1704,28723,444,10,61,6,34,32807],[]),
(0xa0e1600403ce01f87e00f0f1e7bfc0,[0x963605ee82800,0x18854a18d838e0,0x20e9315ee83480,0x18e51396861000],[20539,24639,24627,1212,34,30,42,22,18,10,6,2,32783,1552,816,32815,1708,1820],[]),
(0xa01f60043c0c0187e1ef0f01e7bfc0,[0x1566391ee82980,0x18eb2918a839e0,0xd020812c835c0,0x18e51396861000],[20539,20531,28735,1212,34,1456,42,26,22,18,32799,1704,10,6,1952,1824,32783,2,61],[]),
(0xa6016000f833800f83e1f1f3effc00,[0x86e6848c83c00,0x1d492996e83d00,0x10606858f74040,0x19674a1ee828a0,0x18e51396861000],[20543,20539,28727,952,26,22,42,34,14,10,6,2,32787,1704,1208,1568,1468],[]),
(0x8f01c0019c063cc781e0f70e07bfc0,[0xc48005a783dc0,0x198a2156e83d20,0x44341de0835c0,0x292e619043c0a0,0x18e51396861000,0x1d0e185424c000],[20539,24639,28727,824,22,18,46,38,30,10,6,2,32783,1076,1308,49,1596],[]),
(0xa1c16000f83c000f83e1f1f3effc00,[0x1cc55a58a74100,0x4027919073460,0x18e54258b83940,0xc4f701a183080,0x18e51396861000],[20539,24639,24627,1212,34,42,1468,26,22,1704,57,14,10,6,2,952,1556,32787,17,1712],[]),
(0x93c1300478207f0003e1f1f3effc00,[0x1d883154b825c0,0x20aa59d904b8c0,0x46e6808b83c40,0x1ca64316903940,0xc0d709e181160],[20539,20527,28735,1596,1708,1332,38,30,26,22,1068,61,568,14,10,2,33,6],[]),
(0x3801980238007c0ffc01f1f3effc00,[0x192b7958e820e0,0x18af621c702d20,0x4801b5cf82840,0x4a711a383c20,0xda40082e829e0],[16447,20539,24631,1464,1324,1212,34,26,22,956,53,41,1328,1588,57,29,56],[])]

set_option maxRecDepth 9999 in
private def da_16_1 : Ds := [
(0x3301b0021c003c07b1f8f70e07bfc0,[0x18af625ca82c80,0x194b7958e82480,0x44870da783c00,0x2e68d0259de0,0x10208cef839a0,0x1885531e974160],[20543,20539,24631,1464,1068,30,38,1340,22,18,824,1712,1852,6,2,32779,41],[]),
(0x30c1b00078007fc003e1f1f3effc00,[0x1003685d07ac40,0x106e589e183400,0xc8e13d6183400,0xc8d00562839e0,0x10ee6856f12000],[20543,20539,24631,1080,30,1460,2,6,10,14,32787,1340,38,17],[]),
(0x1e01980238107c0f9c01f1f3effc00,[0x1003685d07a840,0x106e509e183400,0x106a689c183c00,0x106a709a183c00,0x10ee6856f12000],[20543,20539,24631,1464,1324,1596,34,2,6,10,14,32787,1204,956,17],[]),
(0xa00f70047000e01f87e3f3f7ff8000,[0x29693a1a67c180,0x9c02902d64060,0x1d0f61a095b940,0x254b321a783d80,0x2e69183808a0,0x5c01958d30880],[24639,24635,24631,1080,30,26,42,38,18,14,6,2,308,1700,1536,700,53],[]),
(0x8f01038780063cc781e0f70e07bfc0,[0x82e6806783d00,0x14c4531a97c160,0xce20050f839a0,0x40d70de8208e0,0x10c54a9eb6c180,0xc20409a77c1c0,0x10c562daa83d20],[24639,24635,24631,1592,46,38,30,22,18,10,6,2,820,440,33,41,1308,13],[]),
(0x91c1380438207f8003e1f1f3effc00,[0x86e6848b83c00,0x1ca6429d05b120,0xc8b005a283dc0,0xc22011ae83d60,0x40d70deb40880],[24639,24635,24631,1592,38,34,1332,26,22,14,10,6,2,1696,568,32799],[]),
(0x380198023c03c007fe00f0f1e7bfc0,[0x86c705aa83c00,0x14cb79127821c0,0x10c981567439e0,0x30011208d518a0,0x22531f073460],[16447,20539,28727,1464,444,10,6,2,1456,1204,34,37,1568,32811,22,18,32795,41],[]),
(0x3301b0007c01c33801e0f0f1e7bfc0,[0x86c705ab83c00,0x86f635c082c20,0x1d0a2920663920,0x14c8525c783c80,0x18e51396861000],[20543,20539,24627,1328,38,1700,2,6,10,30,1080,41,444,13,1852,1436,32795,32791,45,32787],[]),
(0x2e01e00043c03d781e00ff01e7bfc0,[0x18ec711a983ca0,0x1ccf615cd82480,0x46a7096883c00,0x148c71da953cc0,0x1ccc7912d838a0,0x4a7850383960],[20543,20539,28727,1080,1568,1456,26,22,18,32799,1208,1072,1316,45,1724,1468],[]),
(0x7801e00007c07df07c01f1f3effc00,[0x1ca86b1f071920,0x2126395ec839a0,0xc820816f829c0,0x5e220cca2b800],[20543,58,32771,32823,50,1456,42,34,30,26,22,1208,14,10,6,32787],[]),
(0xc01e7804c033c00781ef0f01e7bfc0,[0x1d66215ee829a0,0x1cc5229cf83560,0x1d6d2154e83cc0,0x114d2996e43ce0,0x443425d068180],[20535,24635,28735,1596,1460,42,34,1192,26,22,18,37,952,10,2],[]),
(0x8781e00031c31d9c670070771c1df8,[0x152d1910f83980,0x961019ee828e0,0x112568dcf82180,0x8ca080ef83960,0x18e51396861000],[24639,24635,28727,50,1456,42,34,26,2,6,18,14,928,696,1176,29,53,32779,700,936],[]),
(0x50e13c0003f83cc00e0700f1e7bfc0,[0x86f58141825c0,0xd697054f80040,0x14cc691c782d00,0x10c53b5c95b100,0x14866a1c75b200],[20527,24639,1596,1324,38,1840,30,1060,22,18,41,10,6,2,33,32783,32795],[]),
(0x2f01cc011c01c10781e700f1e7bfc0,[0x823035cc83d20,0x86f485ae83000,0x20eb299aa64080,0x20ea5992564080,0x1a978d8e38440,0x1486521f072ce0,0x46978182835c0],[24639,24635,24631,1336,30,1076,22,18,10,6,2,444,1180,49,1468,1708],[]),
(0x3e01780403c3c0781e00f0f1e7bfc0,[0x19a72152e821e0,0x1cc5235c883d20,0x58200d6f829c0,0x10a6425c77b1a0,0x19a5425ee810e0,0xc4c005ca83d60],[24639,24635,28727,1592,42,1460,34,26,22,18,952,6,2,316],[]),
(0x7c01f0007807800f83e1f1f3effc00,[0x2d493a1a5640c0,0x19053ade974140,0xc82081af831c0,0x18e51396861000,0x1023009ec839a0],[24639,58,28727,50,1456,42,38,30,26,22,1080,14,10,6,32787,2,1944],[]),
(0xa0e07c0703ce00380e00f0f1e7bfc0,[0x86b0818a839e0,0x2127299e4541a0,0x46252dcf83000,0x40c7adc320940,0xd420056e83d80,0x10a63a588741a0],[24639,24627,1724,1456,42,34,30,22,18,10,6,2,816,32783,1192,45,25,13],[]),
(0x38e1638403ce01c07000f0f1e7bfc0,[0xc41601ea83960,0x9830816f829c0,0x24e8219f0734a0,0x316a080c329040],[24627,24623,42,28735,1724,34,30,22,18,10,6,2,816,32783,1552,57,53],[]),
(0x7e01f80003c03c079e0f0f01e7bfc0,[0x358b3994544080,0x460509e874120,0x14e4699ec74160,0x803521d078520,0x358b215464a0e0],[28735,58,28727,50,46,38,34,26,22,18,10,6,2,1324,952,41,61],[0x41ee6b16a4a0e62906208001003f00]),
(0x701fc079c01c03801e0f0f01e7bfc0,[0xc40505a85c120,0x2928189e174000,0x31ab31c640c0a0,0x18e51396861000],[24631,50,46,28687,10,6,2,58,38,34,32811,1956,26,22,18,952,53,1340,13,41],[0x358b83dca4a0e6290620800100380f]),
(0x453148c4181c633010e0787c039df8,[0x8277b1a082dc0,0x44f3816c835c0,0x14c84a9e383880,0xc856a60a31d00,0x31cf388ab30020,0xd09590c7515a0,0x398f388a134000],[24639,24635,24631,24623,22,824,14,6,2,1556,540,1332,908,1952,45,1084,952,1204],[]),
(0x2b06186c003c007f800f071e3bdc0,[0x8237b94c83400,0x44d629c383c00,0x2d283958483cc0,0x1d25321e483960,0x44f029ab70d80,0x29ec106035b400],[20543,20539,20535,24627,948,820,6,2,32779,1208,24619,61,25,1448,57,700,24591,21,33,17],[]),
(0x12c06606060f0003e3027074e3e1f8,[0x44c6bcaa83800,0x9af281cc80540,0x82f2b94083580,0x1d24321e383560,0x10683a5c683d60,0x1ed629c548820],[20543,20539,20535,24627,1204,1076,14,6,2,32779,572,672,41,9,57,1448,17,24619,61,1804],[]),
(0x14c060c66001e003bc198070e39df8,[0x5e270149831a0,0x14c43a1ab83860,0x3dcc6820a40820,0x18e51396861000],[20543,20539,20535,24627,820,22,30,1072,53,61,14,6,2,1172,572,17,37,1292,9,1448,1812,1580,1564,41,32779,33],[]),
(0x19803c066010e10380e38470fc1df8,[0x10ab40dca83ce0,0x5e2031a6825c0,0x1af089cc19920,0x4497358683c00,0x4067b1ae82440],[20543,20539,20535,24627,1332,1192,18,14,696,49,6,2,21,32779,1580,57,9,812,25,61],[]),
(0x538136040e2b020387107380e39df8,[0x10ab1a5c783cc0,0x44a731a0821e0,0x1cc9291436c160,0x18eb1a5046a8a0,0x98a021ed83820],[24639,24635,24627,24619,26,936,18,14,6,2,28695,1836,1548,1304,33,688,1048,57,1464,1340,308],[]),
(0xb00f0e018e1f03e000e073871c1df8,[0x4403a18d5c0c0,0x29e92910e3c060,0x40d708eb41980,0x44d7010c34160,0x20e6689e14c000,0x11c32a98f5c120,0x10ae78d6964140,0x148e7a57060d40],[24635,28735,1724,1336,38,46,30,26,18,14,6,2,32791,1792,28707,49,1972],[]),
(0xb00e3e078e0700e000e073871c1df8,[0x4403a18d5c0c0,0x114558dee82580,0x2d8e51003124a0,0x152b1914e83d80,0x1d06089e0541a0,0x44043586740e0,0x298928cef32c80],[24627,46,24619,38,28735,30,26,18,14,6,2,300,700,1536,41,61,57,33],[]),
(0x4c71c0387018e31c00e073f7ff8000,[0x4402158d7c060,0x1a15888f28d80,0xcad7104a04120,0x316f6890134000,0x29c9290ed44060,0x20e683d2b53980,0x2de0430470c0c0,0xc8d514100b920],[24631,28735,1852,1588,46,38,2,6,30,26,18,14,696,21,1304,41,1708],[]),
(0x7e01f80fc01fc3f8fe0f0f1e00000,[0x18a4189213c000,0x3dcd1898154000,0xc41201e6734a0,0x3dae005835a840,0x403389e673480,0x801819e570c80],[28735,58,54,46,42,32819,34,30,22,18,10,6,2,28687,61,25,440,404,13,28699],[]),
(0xc380303e0e071ce3bf1f8000001df8,[0x2d788e941940,0x10ae41d835c0c0,0x82d41d404c0c0,0x31eb2154e4c060,0x80d7850934140,0x20c7689c11c000],[24639,24611,30,26,46,38,18,14,33,6,2,61,1024,57,53],[])]

set_option maxRecDepth 9999 in
private def da_16_2 : Ds := [
(0x918798010ce33218618c3c3618331e,[0xd62424ef741a0,0x15840a9ee44000,0x38eb5046614000,0x2cee68c2801840,0x148c7292144000,0x2e6156a34080,0x25e81898b241a0,0x86d71de644160,0x54031d8b2c1c0,0x10ac705ea44000,0xdab3092e83ce0],[24635,24623,28735,1340,2,172,34,26,18,10,1196,1440,440,57,176,1168,1928,1408,29,1688],[]),
(0x2066619b3c3301806000f0f1e7b300,[0xc4f0adb070140,0x2507291d07b0c0,0x1ccf2a55059100,0x114531c090ad00,0x40a2907013160,0xc4d005f072980,0x18ef4256d515c0,0x14c45a92141c00,0x3cd07214d59d20],[24639,24627,1468,42,34,1200,26,18,10,2,424,45,672,1552,1952,5,1960,49,440,53],[]),
(0x6067819bc03c000781ef0f01e7b300,[0x118531c0b0b540,0x28cb73ca921d00,0x29cb31d2543c80,0x3d4e4a0e332c40,0x25c81896153c00,0x10b031c2a03560,0x8704258f681c0,0x28eb7b88929a00,0x3010c892b100,0x31b021466104e0,0x213073c0b08d40,0x2d4e39930411e0,0x31a4004d0388a0,0x1967291ec72a00,0xc50081ed72180],[28735,58,28727,50,42,34,26,18,10,2,28719,53,37,13,5,21,45,1152],[]),
(0x1b803864c333001e060f0300618cde,[0x1487189d06b0c0,0x34ce52ca121c00,0x304f424a120c00,0x296d484d03a000,0x212c5807012820,0x148e399f060da0,0x148f189b071d80,0x148263ce333920],[24639,24635,24631,24627,2,28679,26,10,18,1048,1288,29,13,1332,1816,424,1280,1840,1568,1928,444,952,168,53,1464,180,176],[]),
(0x1b80381cc0f301180600c0c1e7bfc0,[0x1ccb2b910511a0,0xc4a601b05bc20,0x1487625d033d00,0xc4c52de173400,0x40a10d3043160,0x40c10d104a9e0,0x1ccd4957072080,0x10ac6b902499e0,0xc4f5a9c163400,0x2c4a7342700cc0,0x3d89188a123800,0x18eb4a1a071540],[24639,24635,24631,24627,2,28679,26,18,10,1332,1192,1464,33,1568,41,1840,1836,61,53,1680,1212,692,1316],[]),
(0x6619e06000c00d98660c0c01e7bfc0,[0x298b2184f1b4e0,0x1ccc52c902bda0,0x18e56b1e872c80,0xc48005906ad20,0xc2a40a0c5a400],[20535,50,24623,42,24615,34,26,936,37,18,45,672,53,2,29,10,21,5,1456,13,1200,61],[]),
(0x661860780cc0cd98660c0c01e7b300,[0xc4b081b062140,0xc4a4a1a15b000,0xc49634100a900,0x2d8a188e133400,0xc48005906ad20,0xc4c52d30405a0,0x2d4f188e133000],[24631,50,24623,42,24615,34,26,2,18,10,936,45,37,168,5,1408,29,21,664,912,53],[]),
(0xf800019803cc307878033331e7b300,[0x212f69c441b8c0,0x1586091af3a800,0x298b205a271400,0x1ccf61130434a0,0xc4b0053043d40,0x19a929dcf43200,0x35cb3a19051920,0x5451818f22e00,0xc4b7c1c052020,0xd68089cf4a800,0x25105b8e27b460,0x280b2b02d11200],[24639,24635,1592,1456,2,28679,34,26,18,10,1708,57,49,45,1332,41,1832,53,37,13,21,956,424],[0x2d507b9ac4a0e62906208001207c00]),
(0x181e78633c3f000000033331e7b300,[0xc4b005104b540,0x2d0a188e132400,0x2cea2912141a00,0x286b6010548820,0x40e1b0822c1a0,0x302d2b86f10200],[20527,42,24599,18,24583,2,10,28687,34,21,26,5,28711,45,680,168,49,29,37,13,57],[0x41ee6b16a4a0e62906208001200c33]),
(0x28661998c3cc31f878000001e7b300,[0x30a8510e133400,0xc414a17053c00,0x1ccd215f072580,0x4036293011560,0x10a70258668500,0x148c41c060a5a0,0xc4b4a1c153c00,0x20292904718200,0x308573426028e0,0x2504188c12bc00,0x6a4856414100,0x15248182d020e0],[24627,24619,24615,34,26,18,10,2,41,21,45,5,1296,1560,680,49,1536,57,37],[]),
(0xa19908193c04cc79a1ecfc00003300,[0xc81888d29c20,0x40329910690e0,0x40810cb079da0,0x4082905069de0,0x1cce2907060540,0x1cc4189412b000,0x18e5081cf50c80,0x1dc61894123000,0x31cb3895049860,0xd87689c132c00,0x2431d0578a00],[24635,24611,24607,26,18,10,2,57,29,21,13,1808,1800,61,696,37,45,440,1448,1836,1960,1712],[]),
(0x3c0f71c071c7e0e0381c0000001df8,[0x1d06104ae24000,0x2d49009ac24020,0x14833bd684c0c0,0x2926608811ac00,0x440439464c0e0,0x292d0b07020160],[24623,42,38,24611,30,26,18,14,6,2,24599,33,280,9,45,32823,1408,61],[]),
(0xb618580c0f03099c063c0c1ff8000,[0x148110d1062800,0x1544188e143400,0xc455b41023d40,0xc415bc90035c0,0x3d6e188c14b400,0x148c081b038900,0x1488188e162800,0x148c189013a800,0x15a4188e162800,0x148c5341040ce0,0x5cf4006c14120,0x14e86901060940],[24639,24635,24631,1080,2,24583,18,10,1312,61,53,41,5,49,824,29,828,1180,33,13,916],[]),
(0xd180a18481442b0520b30c02760f0c,[0x3868489a009de0,0x200e7856311120,0x12e788c80b060,0x9c01a56f41c20,0x38eb188c86a600,0xc44856f63a00,0x24ea70d8130a00,0x10223dcc58600,0x3d4c1a482284e0,0x39a6404e058c80,0x148d7a96343200,0xd270a84d73cc0,0x2986790e149400,0x2c0e6190711200,0x3146790e049420,0x25c611c2c00d60,0x38015a12d30a00,0x3ca25310919200,0x148f5a14263400,0x242f7014219a00,0x98b480ae3bcc0,0x24613b9e6509a0,0x35653410a238e0,0x198a040e14ac80],[24639,24579,24635,61,17,53,57,21,45,41,25,49,29,37,13,9,33,5,1,564,1836,1580,416],[])]

set_option maxRecDepth 9999 in
private def da_17_0 : Ds := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0x20e6208a188c00,0xc25398404a080],[62,58,54,50,46,42,38,41027,30,26,22,18,14,10,6,2,36899,33],[0x8c1ee6b16a4a0e629062080000001ff]),
(0xc00000fffc001fc1fc3f8fe7f7ffe00000,[0x358b3a14f8c120,0x18a4008618c1c0,0x4403160438dc0],[12355,50,46,42,38,34,30,36919,36927,832,22,18,14,10,6,2],[]),
(0xe0003f0003f81fc1fc3f8fe7f7ffe00000,[0x298e4a1678c1a0,0x148f188c18c000,0x308512d0f83540,0x8a3090c08be00],[16451,32831,1600,46,42,38,34,30,1976,1852,54,36891,22,18,14,10],[]),
(0xf0001f0003f81fc1fc3f8fe7f7ffe00000,[0x292d41d6e8c180,0x148f188c18c000,0x10a6088608c1e0,0x308512d0f83540],[20547,28735,1472,42,38,34,30,54,50,1852,1968,36891,22,18,14,10],[]),
(0x8780f00003f81fc1fc3f8fe7f7ffe00000,[0x25476b9ec44560,0x31cd426078ad40,0x148f188c18c000,0x308512d0f83540],[24643,24639,1856,54,50,46,38,34,30,1340,832,22,2096,65,18,14,36875],[]),
(0xf000007e01fbf03f001f87e3f3f7ff8000,[0x2d4f3a1268c1c0,0x148d8098188c00,0x308512d0f83540,0x1d6a72209899e0],[20547,32831,58,1720,50,1472,42,38,34,30,26,36887,18,53,14,10,1840],[]),
(0xf8000f803e000fc0fc1f87e3f3f7ff8000,[0x250d3994c8c160,0x148f809c188c00,0x10a30be00889c0,0x308512d0f83540],[24643,28735,58,1720,50,46,38,34,30,26,1344,704,18,14,10],[]),
(0xfc00003e00f807cf81f07c01f1f3effc00,[0x25c8299f08b4e0,0x20e97b605899c0,0x15a6425d053ce0,0x316a1062078c80],[28739,28735,58,54,1588,46,42,34,30,26,22,1216,49,65,10,37],[]),
(0x3f007e01f80003c03c079e0f0f01e7bfc0,[0x14e67118f6ae00,0x41ee31c650c480,0x2548189a064420,0x188762dd1815a0,0xc405060974500],[28739,62,58,32823,50,46,38,34,26,22,18,10,6,2,53,940,65],[]),
(0xc33181e78633c3f000000033331e7b300,[0x18eb820892bd40,0x148152dd161c00,0x41ed3a5d161900,0x31b008dd178040,0x25065aa1178ce0,0x1cc583d71525c0,0x1486080ea7b960,0x18a684832b840,0x38aa610e133c00,0x288b79c29014c0,0x31cd081e381220],[24623,42,28739,34,2,10,26,18,37,53,61,2056,1792],[])]

set_option maxRecDepth 9999 in
private def da_18_0 : Ds := [
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0x39f062e2d92540,0x1ca8180c290480,0x314d73c491ae20],[66,62,58,54,50,46,42,38,41031,40995,30,26,22,18,14,10],[])]

set_option maxRecDepth 9999 in
private def La_16 : List ℕ := [0x1fe07f83fc3fc7f9feffff0000000,0xc00003ffe001fc3f8fe7f7ffe00000,0xe00001fbf03f001f87e3f3f7ff8000,0xf0003e000fc0fc1f87e3f3f7ff8000,0x8781e0000fc0fc1f87e3f3f7ff8000,0xe0007c001fc1fc3f8fe7f7ffe00000,0xf00001f80fdf03e007e3f3f7ff8000,0xf80000f807cf81f07c01f1f3effc00,0xf0003c001fc1fc3f8fe7f7ffe00000,0xf8001e00f000fc1f87e3f3f7ff8000,0xfc0000f807c07cf03c1e01f3effc00,0xc780e0070000fc1f87e3f3f7ff8000,0x1fc070fb87f87c00000001f3effc00,0x3f80c1fe0fc0000007e3f3f7ff8000,0x3fe0ff87fc7fcffbffff000000000,0x607ffe000000001f87e3f3f7ff8000,0x9801800107ef800ffc01f1f3effc00,0x9c018001f8207cf003e1f1f3effc00,0x91c18001f8207f8003e1f1f3effc00,0x93c18001f8207f0003e1f1f3effc00,0x903f800107ef82007c01f1f3effc00,0x9e018000c3f3c00781ef0f01e7bfc0,0x1c01c00178087c0f83fe01f3effc00,0xa60160043c003d87e1ef0f01e7bfc0,0xa0e1600403ce01f87e00f0f1e7bfc0,0xa01f60043c0c0187e1ef0f01e7bfc0,0xa6016000f833800f83e1f1f3effc00,0x8f01c0019c063cc781e0f70e07bfc0,0xa1c16000f83c000f83e1f1f3effc00,0x93c1300478207f0003e1f1f3effc00,0x3801980238007c0ffc01f1f3effc00,0x3301b0021c003c07b1f8f70e07bfc0,0x30c1b00078007fc003e1f1f3effc00,0x1e01980238107c0f9c01f1f3effc00,0xa00f70047000e01f87e3f3f7ff8000,0x8f01038780063cc781e0f70e07bfc0,0x91c1380438207f8003e1f1f3effc00,0x380198023c03c007fe00f0f1e7bfc0,0x3301b0007c01c33801e0f0f1e7bfc0,0x2e01e00043c03d781e00ff01e7bfc0,0x7801e00007c07df07c01f1f3effc00,0xc01e7804c033c00781ef0f01e7bfc0,0x8781e00031c31d9c670070771c1df8,0x50e13c0003f83cc00e0700f1e7bfc0,0x2f01cc011c01c10781e700f1e7bfc0,0x3e01780403c3c0781e00f0f1e7bfc0,0x7c01f0007807800f83e1f1f3effc00,0xa0e07c0703ce00380e00f0f1e7bfc0,0x38e1638403ce01c07000f0f1e7bfc0,0x7e01f80003c03c079e0f0f01e7bfc0,0x701fc079c01c03801e0f0f01e7bfc0,0x453148c4181c633010e0787c039df8,0x2b06186c003c007f800f071e3bdc0,0x12c06606060f0003e3027074e3e1f8,0x14c060c66001e003bc198070e39df8,0x19803c066010e10380e38470fc1df8,0x538136040e2b020387107380e39df8,0xb00f0e018e1f03e000e073871c1df8,0xb00e3e078e0700e000e073871c1df8,0x4c71c0387018e31c00e073f7ff8000,0x7e01f80fc01fc3f8fe0f0f1e00000,0xc380303e0e071ce3bf1f8000001df8,0x918798010ce33218618c3c3618331e,0x2066619b3c3301806000f0f1e7b300,0x6067819bc03c000781ef0f01e7b300,0x1b803864c333001e060f0300618cde,0x1b80381cc0f301180600c0c1e7bfc0,0x6619e06000c00d98660c0c01e7bfc0,0x661860780cc0cd98660c0c01e7b300,0xf800019803cc307878033331e7b300,0x181e78633c3f000000033331e7b300,0x28661998c3cc31f878000001e7b300,0xa19908193c04cc79a1ecfc00003300,0x3c0f71c071c7e0e0381c0000001df8,0xb618580c0f03099c063c0c1ff8000,0xd180a18481442b0520b30c02760f0c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_15_0 : ∀ p ∈ mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2 ++ (mp da_15_3 ++ (mp da_15_4 ++ (mp da_15_5 ++ (mp da_15_6 ++ (mp da_15_7))))))), St 0 1 [(10, 2286572151)] 15 La_16 p :=
  st_append (bat_ok (by decide) (by decide) da_15_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_15_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_15_1 : ∀ p ∈ mp da_15_8 ++ (mp da_15_9 ++ (mp da_15_10)), St 0 1 [(10, 2286572151)] 15 La_16 p :=
  st_append (bat_ok (by decide) (by decide) da_15_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_9 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_15_10 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_15 : (mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2 ++ (mp da_15_3 ++ (mp da_15_4 ++ (mp da_15_5 ++ (mp da_15_6 ++ (mp da_15_7)))))))) ++ ((mp da_15_8 ++ (mp da_15_9 ++ (mp da_15_10)))) = TB := by decide +kernel

set_option maxRecDepth 9999 in
private def La_17 : List ℕ := [0x1ff03fe0ff87fc7fcffbffff000000000,0xc00000fffc001fc1fc3f8fe7f7ffe00000,0xe0003f0003f81fc1fc3f8fe7f7ffe00000,0xf0001f0003f81fc1fc3f8fe7f7ffe00000,0x8780f00003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xfc00003e00f807cf81f07c01f1f3effc00,0x3f007e01f80003c03c079e0f0f01e7bfc0,0xc33181e78633c3f000000033331e7b300]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_16_0 : ∀ p ∈ mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2)), St 0 1 [(10, 2286572151)] 16 La_17 p :=
  st_append (bat_ok (by decide) (by decide) da_16_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_1 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_16_2 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_16 : (mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2))) = La_16 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_18 : List ℕ := [0x1ff01ff03fe0ff87fc7fcffbffff000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_17_0 : ∀ p ∈ mp da_17_0, St 0 1 [(10, 2286572151)] 17 La_18 p :=
  bat_ok (by decide) (by decide) da_17_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_17 : (mp da_17_0) = La_17 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_19 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_18_0 : ∀ p ∈ mp da_18_0, St 0 1 [(10, 2286572151)] 18 La_19 p :=
  bat_ok (by decide) (by decide) da_18_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_18 : (mp da_18_0) = La_18 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_20 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z0 : List (ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z0 : Z0.map Prod.fst = [] ∧ ∀ c ∈ Z0, shOk 20 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y0 : ∀ c ∈ [], ∃ c' ∈ Z0.map Prod.snd, (∀ x < 21, edgeBit c' 0 x = false) ∧
    ∀ x < 20, ∀ y < 20, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z0.1 ▸ sh_ok Z0 z0.2

set_option maxRecDepth 9999 in
private def Z1 : List (ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z1 : Z1.map Prod.fst = [] ∧ ∀ c ∈ Z1, shOk 19 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y1 : ∀ c ∈ [], ∃ c' ∈ Z1.map Prod.snd, (∀ x < 20, edgeBit c' 0 x = false) ∧
    ∀ x < 19, ∀ y < 19, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z1.1 ▸ sh_ok Z1 z1.2

set_option maxRecDepth 9999 in
private def Lg1_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z2 : List (ℕ × ℕ) := [(0x1ff01ff03fe0ff87fc7fcffbffff000000000, 0x7fc03fe03fe07fc1ff0ff8ff9ff7fc00000000000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z2 : Z2.map Prod.fst = La_18 ∧ ∀ c ∈ Z2, shOk 18 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y2 : ∀ c ∈ La_18, ∃ c' ∈ Z2.map Prod.snd, (∀ x < 19, edgeBit c' 0 x = false) ∧
    ∀ x < 18, ∀ y < 18, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z2.1 ▸ sh_ok Z2 z2.2

set_option maxRecDepth 9999 in
private def dg2_19_0 : Ds := [
(0x7fc03fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x4a0e6208a198c00,0x1808532441620e0,0x835ee62a2b98240],[3,6,10,14,18,22,26,30,34,50,54,58,62,66],[])]

set_option maxRecDepth 9999 in
private def Lg2_20 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg2_19_0 : ∀ p ∈ mp dg2_19_0, StV [(11, 2286572151)] 19 Lg2_20 p :=
  batV_ok (by decide) dg2_19_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg2_19 : (mp dg2_19_0) = Z2.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg2_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z3 : List (ℕ × ℕ) := [(0x1ff03fe0ff87fc7fcffbffff000000000, 0x3fe03fe07fc1ff0ff8ff9ff7fc00000000000), (0xc00000fffc001fc1fc3f8fe7f7ffe00000, 0x1800000fefe0007f03f83f87f1fcfefe0000000), (0xe0003f0003f81fc1fc3f8fe7f7ffe00000, 0x1c0003f0001fc07f03f83f87f1fcfefe0000000), (0xf0001f0003f81fc1fc3f8fe7f7ffe00000, 0x1e0001f0001fc07f03f83f87f1fcfefe0000000), (0x8780f00003f81fc1fc3f8fe7f7ffe00000, 0x10f00f00001fc07f03f83f87f1fcfefe0000000), (0xf000007e01fbf03f001f87e3f3f7ff8000, 0x1e000007e00fcfc07e001f83f0fc7e7efc00000), (0xf8000f803e000fc0fc1f87e3f3f7ff8000, 0x1f0000f801f0003f01f81f83f0fc7e7efc00000), (0xfc00003e00f807cf81f07c01f1f3effc00, 0x1f800003e007c01f1f01f03e007c3e3e7df0000), (0x3f007e01f80003c03c079e0f0f01e7bfc0, 0x7e007e00fc0000f0078078f03c1e01e3cf7800), (0xc33181e78633c3f000000033331e7b300, 0x1866181e3c30cf07e00000000cc661e3cc6000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z3 : Z3.map Prod.fst = La_17 ∧ ∀ c ∈ Z3, shOk 17 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y3 : ∀ c ∈ La_17, ∃ c' ∈ Z3.map Prod.snd, (∀ x < 18, edgeBit c' 0 x = false) ∧
    ∀ x < 17, ∀ y < 17, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z3.1 ▸ sh_ok Z3 z3.2

set_option maxRecDepth 9999 in
private def dg3_18_0 : Ds := [
(0x3fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x41526088e090c80,0x290403982352120],[3,6,10,14,18,22,26,30,34,42,46,50,54,58,62,66,37],[0x128c1ee6b16a4a0e629062080000003ff]),
(0x1800000fefe0007f03f83f87f1fcfefe0000000,[0x212a5b6300b1c0,0x725a052d888ca00,0x190c03944f8c820,0x184023be2641480,0x20cef008c1944a0],[3,6,10,14,18,22,26,54,50,46,42,38,34,1860,2212],[]),
(0x1c0003f0001fc07f03f83f87f1fcfefe0000000,[0x1881131424440e0,0x290c3080e294600,0x4292062dae8c9e0],[3,6,10,14,18,22,26,58,50,46,42,38,34],[]),
(0x1e0001f0001fc07f03f83f87f1fcfefe0000000,[0x180223c224418a0,0x290c3080e294600,0x1802229a1169c80,0x4a80d5b1127c5c0],[3,6,10,14,18,22,26,34,38,42,46,54],[]),
(0x10f00f00001fc07f03f83f87f1fcfefe0000000,[0x806229211418e0,0x31464100e194220,0x5a5486ba0f90180,0x6b80f42d928a920],[3,6,10,14,18,22,26,34,38,42,1472,2236,2232,2228],[]),
(0x1e000007e00fcfc07e001f83f0fc7e7efc00000,[0x8c023362e39480,0x310a20046e945a0,0x1002e88da6790a0,0x62d508a5e790100,0x400ea83e2b0b120],[3,6,10,14,18,22,62,30,34,38,42,46,54],[]),
(0x1f0000f801f0003f01f81f83f0fc7e7efc00000,[0x82f8920660ca0,0x198851020193e20,0x1844079a2539200,0x49d487362b90180,0x7358052de784900],[3,6,10,14,18,22,62,54,50,1852,42,38,34,30,2204,25,836],[]),
(0x1f800003e007c01f1f01f03e007c3e3e7df0000,[0x2dac20dc2784a0,0x7b8104a96769900,0x188ad0808b94580,0x73e00525a7648c0,0x3014941de283a20,0x3992883e2e90140],[3,6,10,14,18,62,58,50,46,2092,38,34,30,26,41,69,21,1348],[]),
(0x7e007e00fc0000f0078078f03c1e01e3cf7800,[0x298076222d83dc0,0x8c1e0104e431460,0x20c227c17248220,0x204401a62b83d40,0x29d0683dd168240,0x5a92020da264820,0x639b22a166500e0],[3,6,10,14,66,62,54,50,42,38,30,26,22,45,69],[]),
(0x1866181e3c30cf07e00000000cc661e3cc6000,[0x280c75b1e980500,0x502272260b43860,0x293162d0481c60,0x280c283d6161da0,0x2996f380500b100,0x3140862df2808e0,0x4a80c20cf244560,0x20d6e1054d4b000,0x104ad58cc47b000,0x1ca86c191599e0,0x20d2e585428b000,0x1056d20cce2b000,0x880d6187222ca0,0x4a81120d12831c0,0x88057357230de0,0x8c24f49dc06a900],[3,6,14,22,46,38,30,9,49,41,33,25],[])]

set_option maxRecDepth 9999 in
private def dg3_19_0 : Ds := [
(0x7fe03fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x4a0e6208a198c00,0x1808532441620e0,0x63e4a736005ce20],[75,3,6,10,14,18,22,26,30,34,50,54,58,62],[])]

set_option maxRecDepth 9999 in
private def Lg3_19 : List ℕ := [0x7fe03fe03fe07fc1ff0ff8ff9ff7fc00000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg3_18_0 : ∀ p ∈ mp dg3_18_0, StV [(11, 2286572151)] 18 Lg3_19 p :=
  batV_ok (by decide) dg3_18_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg3_18 : (mp dg3_18_0) = Z3.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg3_20 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg3_19_0 : ∀ p ∈ mp dg3_19_0, StV [(11, 2286572151)] 19 Lg3_20 p :=
  batV_ok (by decide) dg3_19_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg3_19 : (mp dg3_19_0) = Lg3_19 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg3_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z4 : List (ℕ × ℕ) := [(0x1fe07f83fc3fc7f9feffff0000000, 0x1fe03fc0ff07f87f8ff3fdfe000000000), (0xc00003ffe001fc3f8fe7f7ffe00000, 0xc00001fdf8003f83f87f1fcfefe0000000), (0xe00001fbf03f001f87e3f3f7ff8000, 0xe00000fcfc07e001f83f0fc7e7efc00000), (0xf0003e000fc0fc1f87e3f3f7ff8000, 0xf0001f0003f01f81f83f0fc7e7efc00000), (0x8781e0000fc0fc1f87e3f3f7ff8000, 0x8780f00003f01f81f83f0fc7e7efc00000), (0xe0007c001fc1fc3f8fe7f7ffe00000, 0xe0003e0007f03f83f87f1fcfefe0000000), (0xf00001f80fdf03e007e3f3f7ff8000, 0xf00000fc03f3e03e003f0fc7e7efc00000), (0xf80000f807cf81f07c01f1f3effc00, 0xf800007c01f1f01f03e007c3e3e7df0000), (0xf0003c001fc1fc3f8fe7f7ffe00000, 0xf0001e0007f03f83f87f1fcfefe0000000), (0xf8001e00f000fc1f87e3f3f7ff8000, 0xf8000f003c001f81f83f0fc7e7efc00000), (0xfc0000f807c07cf03c1e01f3effc00, 0xfc00007c01f00f8f01e07803e3e7df0000), (0xc780e0070000fc1f87e3f3f7ff8000, 0xc7807001c0001f81f83f0fc7e7efc00000), (0x1fc070fb87f87c00000001f3effc00, 0x1fc0387ce1f70f8000000003e3e7df0000), (0x3f80c1fe0fc0000007e3f3f7ff8000, 0x3f8060fd83f00000003f0fc7e7efc00000), (0x3fe0ff87fc7fcffbffff000000000, 0x3fe07fc1ff0ff8ff9ff7fc00000000000), (0x607ffe000000001f87e3f3f7ff8000, 0x607eff0000000001f83f0fc7e7efc00000), (0x9801800107ef800ffc01f1f3effc00, 0x9800c00041f5f000fbe007c3e3e7df0000), (0x9c018001f8207cf003e1f1f3effc00, 0x9c00c0007e040f8f001f07c3e3e7df0000), (0x91c18001f8207f8003e1f1f3effc00, 0x91c0c0007e040fb8001f07c3e3e7df0000), (0x93c18001f8207f0003e1f1f3effc00, 0x93c0c0007e040fb0001f07c3e3e7df0000), (0x903f800107ef82007c01f1f3effc00, 0x903ec00041f5f02003e007c3e3e7df0000), (0x9e018000c3f3c00781ef0f01e7bfc0, 0x9e00c00030f67800780f3c1e01e3cf7800), (0x1c01c00178087c0f83fe01f3effc00, 0x1c00e0005e010f80f81f7803e3e7df0000), (0xa60160043c003d87e1ef0f01e7bfc0, 0xa600b0010f0007987b0f3c1e01e3cf7800), (0xa0e1600403ce01f87e00f0f1e7bfc0, 0xa0e0b00100f1c01f83f003c1e1e3cf7800), (0xa01f60043c0c0187e1ef0f01e7bfc0, 0xa01eb0010f0180187b0f3c1e01e3cf7800), (0xa6016000f833800f83e1f1f3effc00, 0xa600b0003e067000f81f07c3e3e7df0000), (0x8f01c0019c063cc781e0f70e07bfc0, 0x8f00e0006700c78c780f03ce0e03cf7800), (0xa1c16000f83c000f83e1f1f3effc00, 0xa1c0b0003e078000f81f07c3e3e7df0000), (0x93c1300478207f0003e1f1f3effc00, 0x93c098011e040fb0001f07c3e3e7df0000), (0x3801980238007c0ffc01f1f3effc00, 0x3800cc008e000f80fbe007c3e3e7df0000), (0x3301b0021c003c07b1f8f70e07bfc0, 0x3300d80087000780798f63ce0e03cf7800), (0x30c1b00078007fc003e1f1f3effc00, 0x30c0d8001e000fbc001f07c3e3e7df0000), (0x1e01980238107c0f9c01f1f3effc00, 0x1e00cc008e020f80f8e007c3e3e7df0000), (0xa00f70047000e01f87e3f3f7ff8000, 0xa00eb8011c001c01f83f0fc7e7efc00000), (0x8f01038780063cc781e0f70e07bfc0, 0x8f0081c1e000c78c780f03ce0e03cf7800), (0x91c1380438207f8003e1f1f3effc00, 0x91c09c010e040fb8001f07c3e3e7df0000), (0x380198023c03c007fe00f0f1e7bfc0, 0x3800cc008f0078007bf003c1e1e3cf7800), (0x3301b0007c01c33801e0f0f1e7bfc0, 0x3300d8001f003833800f03c1e1e3cf7800), (0x2e01e00043c03d781e00ff01e7bfc0, 0x2e00f00010f0079780f003de01e3cf7800), (0x7801e00007c07df07c01f1f3effc00, 0x7800f00001f00f9f03e007c3e3e7df0000), (0xc01e7804c033c00781ef0f01e7bfc0, 0xc01e3c0130067800780f3c1e01e3cf7800), (0x8781e00031c31d9c670070771c1df8, 0x8780f0000c706399c33801c0e70e073b80), (0x50e13c0003f83cc00e0700f1e7bfc0, 0x50e09e0000f7078c00701c01e1e3cf7800), (0x2f01cc011c01c10781e700f1e7bfc0, 0x2f00e60047003810780f1c01e1e3cf7800), (0x3e01780403c3c0781e00f0f1e7bfc0, 0x3e00bc0100f0780780f003c1e1e3cf7800), (0x7c01f0007807800f83e1f1f3effc00, 0x7c00f8001e00f000f81f07c3e3e7df0000), (0xa0e07c0703ce00380e00f0f1e7bfc0, 0xa0e03e01c0f1c003807003c1e1e3cf7800), (0x38e1638403ce01c07000f0f1e7bfc0, 0x38e0b1c100f1c01c038003c1e1e3cf7800), (0x7e01f80003c03c079e0f0f01e7bfc0, 0x7e00fc0000f0078078f03c1e01e3cf7800), (0x701fc079c01c03801e0f0f01e7bfc0, 0x701ee03c7003803800f03c1e01e3cf7800), (0x453148c4181c633010e0787c039df8, 0x4530a46106038c33008701d0ec01c73b80), (0x2b06186c003c007f800f071e3bdc0, 0x2b030c1b00078007bc003c0e1e1cf3800), (0x12c06606060f0003e3027074e3e1f8, 0x12c033018181e0003b1809c0e4e1d83b80), (0x14c060c66001e003bc198070e39df8, 0x14c0306198003c0039e06600e0e1c73b80), (0x19803c066010e10380e38470fc1df8, 0x19801e0198021c1038070e08e0ee073b80), (0x538136040e2b020387107380e39df8, 0x53809b0103856020383841c700e1c73b80), (0xb00f0e018e1f03e000e073871c1df8, 0xb00e87006383e03e000701c7070e073b80), (0xb00e3e078e0700e000e073871c1df8, 0xb00e1f01e380e00e000701c7070e073b80), (0x4c71c0387018e31c00e073f7ff8000, 0x4c70e01c1c031c31c00701c7e7efc00000), (0x7e01f80fc01fc3f8fe0f0f1e00000, 0x7e00fc03f003f83f87f03c1e1e0000000), (0xc380303e0e071ce3bf1f8000001df8, 0xc380181d8380e38e39f87e000000073b80), (0x918798010ce33218618c3c3618331e, 0x9186cc0043346621830c30d8660c0c61b0), (0x2066619b3c3301806000f0f1e7b300, 0x206630cccf066018030003c1e1e3cc6000), (0x6067819bc03c000781ef0f01e7b300, 0x6066c0ccf0078000780f3c1e01e3cc6000), (0x1b803864c333001e060f0300618cde, 0x1b801c3130c66001e0303c060060c319b0), (0x1b80381cc0f301180600c0c1e7bfc0, 0x1b801c0d303660118030030181e3cf7800), (0x6619e06000c00d98660c0c01e7bfc0, 0x6618f030003001998330301801e3cf7800), (0x661860780cc0cd98660c0c01e7b300, 0x6618303c033019998330301801e3cc6000), (0xf800019803cc307878033331e7b300, 0xf80000cc00f1860783c00cc661e3cc6000), (0x181e78633c3f000000033331e7b300, 0x181e3c30cf07e00000000cc661e3cc6000), (0x28661998c3cc31f878000001e7b300, 0x28660ccc30f1861f83c0000001e3cc6000), (0xa19908193c04cc79a1ecfc00003300, 0xa198840c4f009987990f33d800000c6000), (0x3c0f71c071c7e0e0381c0000001df8, 0x3c0eb8e01c70fc0e01c070000000073b80), (0xb618580c0f03099c063c0c1ff8000, 0xb60c2c0303606099a030f0181efc00000), (0xd180a18481442b0520b30c02760f0c, 0xd18050c12050853051054c18026b0360a0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z4 : Z4.map Prod.fst = La_16 ∧ ∀ c ∈ Z4, shOk 16 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y4 : ∀ c ∈ La_16, ∃ c' ∈ Z4.map Prod.snd, (∀ x < 17, edgeBit c' 0 x = false) ∧
    ∀ x < 16, ∀ y < 16, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z4.1 ▸ sh_ok Z4 z4.2

set_option maxRecDepth 9999 in
private def dg4_17_0 : Ds := [
(0x1fe03fc0ff07f87f8ff3fdfe000000000,[0x62d2a83c4e081a0,0x20c2241d46480a0],[3,6,10,14,18,22,26,30,38,42,46,50,54,58,62,65,33,2084,1028],[0x8c1ee6b16a4a0e629062080000001ff,0x8b9ac5a92881cc520c4178000200203,0x89cc520c418358b5250f70000400207,0x89cc520c418316a4a1ee6800060020f,0x89cc520c4183dcd62d494000080021f,0x89cc520c4183dcd62d4940000a0023f,0x89cc520c4183dcd62d4940000c0027f,0x8b9ac5a92883ce62906208000e002ff,0x8b58b5250f71cc520c4180000400603,0x8b16a4a0f0798a41882e68001000607,0x898a4188307ad4941dcd6000120060f,0x8b16a4a1ee69cc520c4180000600e03,0x8ad4941dcd618a41883078001200e07,0x8a92839a0f71483105ac58001400e0f,0x8bdcd62d4941cc520c4180000801e03,0x8bdcd62d4941cc520c4180000a03e03,0x8bdcd62d4941cc520c4180000c07e03,0x8bce6290620b9ac5a92880000e0fe03,0x8a0e6290620c1ee6b16a4800001fe01]),
(0xc00001fdf8003f83f87f1fcfefe0000000,[0x1844029a0e410e0,0x28c47080c48c1c0,0x20cee104a68c000],[3,6,10,14,18,22,26,50,46,42,38,34,2056,1728,29,960,65,2080,1852,1976],[0x8c1ee6b16a4a0e629062080016040ff,0x8c1ee6b16a4a0e629062080018100ff]),
(0xe00000fcfc07e001f83f0fc7e7efc00000,[0x100237360639480,0x20ca6005d08b440,0x949070cc08b440],[3,6,10,14,18,22,54,46,42,38,34,30,1600,2076,25,2052,832,1972,57,1852],[0x8c1ee6b16a4a0e62906208001a0607f,0x8c1ee6b16a4a0e62906208001c1007f]),
(0xf0001f0003f01f81f83f0fc7e7efc00000,[0x41d207320d0a960,0x525687360c89c00,0x525cb021b08b0e0,0x41c0c5a82e6c120],[3,6,10,14,18,22,54,50,42,38,34,30,1472,1968,2076,45,828,57],[0x8c1ee6b16a4a0e62906208001e07f81,0x8c1ee6b16a4a0e62906208002010f81]),
(0x8780f00003f01f81f83f0fc7e7efc00000,[0x6b160526080b8e0,0x72dac4260a880e0,0x4a147735eb04580,0x3a00b5244c0bdc0,0x2507731eb0a9a0,0x3a50a635ee88160,0x62c0d41e0a70520,0x6b1c958228540e0],[3,6,10,14,18,22,54,50,46,38,34,30,1856,2092,1948,57,828,41],[0x8c1ee6b16a4a0e62906208002207f81]),
(0xe0003e0007f03f83f87f1fcfefe0000000,[0x1844029a0f410e0,0x288c7004908bc60,0x31490188e18bc00,0x4a00a5b04e0c1a0,0x8860395f069880,0x29066089e788200],[3,6,10,14,18,22,26,54,46,42,38,34,1600,1972,2056,29,61],[0x8c1ee6b16a4a0e629062080024080ff,0x8c1ee6b16a4a0e629062080026100ff]),
(0xf00000fc03f3e03e003f0fc7e7efc00000,[0x10c10690263b0a0,0x310a3105b08b000,0x1002d8158471860,0x30c50600818b4a0],[3,6,10,14,18,22,58,30,34,38,42,50,1472,2076,53,1720,25,820,2052,1968],[0x8c1ee6b16a4a0e6290620800280307f,0x8c1ee6b16a4a0e62906208002a1007f]),
(0xf800007c01f1f01f03e007c3e3e7df0000,[0x62c0d191c578440,0x19584081b08ac40,0x80436120b315a0,0x19c7525905bd00,0x188855b60088580,0x62c0d105c479860],[3,6,10,14,18,58,50,46,1964,38,34,30,26,2072,21,53,704],[0x8c1ee6b16a4a0e62906208002c0383f,0x8c1ee6b16a4a0e62906208002e1003f]),
(0xf0001e0007f03f83f87f1fcfefe0000000,[0x1844029a0f410e0,0x19cc2080a48be00,0x31490188e18bc00,0x20820395e361a00,0x31ca3805e288080],[3,6,10,14,18,22,26,34,38,42,54,50,1472,1968,61,29,956],[0x8c1ee6b16a4a0e629062080030080ff,0x8c1ee6b16a4a0e629062080032100ff]),
(0xf8000f003c001f81f83f0fc7e7efc00000,[0x1040f819c459460,0x31483009e18ba00,0x1802271606391e0,0x10ca67060f88080,0x5b1b13a5c878140],[3,6,10,14,18,22,58,30,34,38,50,46,1720,2076,25,832,61],[0x8c1ee6b16a4a0e6290620800340c07f]),
(0xfc00007c01f00f8f01e07803e3e7df0000,[0x6016a191a578440,0x20d65005908a840,0x1844052e0531180,0x7b9a03996962900,0x208a35b20088540,0x6b9e04a187544c0],[3,6,10,14,18,58,54,46,42,1960,34,30,26,61,21,49,704,2072],[0x8c1ee6b16a4a0e62906208003601c3f]),
(0xc7807001c0001f81f83f0fc7e7efc00000,[0x82f80dc6390a0,0x29864105f08b800,0x3a5006a9ec74560,0x208c573e0388400,0x5200762df1725a0],[3,6,10,14,18,22,58,30,34,38,1336,2100,46,2092,50,1932,832,25],[]),
(0x1fc0387ce1f70f8000000003e3e7df0000,[0x480c869d6e629e0,0x6016a188c4404a0,0x499075b1d178140,0x204625160c88160,0x424c77b571501c0],[3,6,10,14,18,58,54,46,42,34,30,26,1560,49,21,37,1192,1984],[]),
(0x3f8060fd83f00000003f0fc7e7efc00000,[0x880d8158438cc0,0x199a4104b08b000,0x520e07a5ab645c0,0x28cd0604448b400,0x425675022c73da0],[3,6,10,14,18,22,58,30,34,38,42,50,1456,2104,25,1676,832],[]),
(0x3fe07fc1ff0ff8ff9ff7fc00000000000,[0x41ca61852488040,0x14272086942cc0,0x214603982852440],[3,6,10,14,18,22,26,30,34,46,50,54,58,62,37],[0x8c1ee6b16a4a0e629062080038003ff]),
(0x607eff0000000001f83f0fc7e7efc00000,[0x41dc052c490b580,0x3146f688818b800,0x429697360c880e0,0x5b120429c76c600],[3,6,10,14,18,22,54,820,46,42,38,34,30,1820,57,1588,1796,49,25,1984,2108],[]),
(0x9800c00041f5f000fbe007c3e3e7df0000,[0x1ccf4284c0c120,0x3a1c93014f8c180,0x1888f684ab8c000,0x20cad005628be00],[3,6,10,14,18,38,34,30,26,1344,700,1944,2052,1844,1924,2072,1592,1856,1468],[]),
(0x9c00c0007e040f8f001f07c3e3e7df0000,[0x804c811e550dc0,0x28c8e081828be00,0x18890785c62b000,0x1888f704ac8c000,0x3a169019508bda0,0x18804714317b200],[3,6,10,14,18,42,34,30,26,700,1944,1720,1924,1216,61,2072,21,1840],[]),
(0x91c0c0007e040fb8001f07c3e3e7df0000,[0x1040c839e431460,0x21443005ee8b200,0x20cae089808be00,0x18890785c92b000,0x4ad403a2066c5e0,0x3a0c052d8d7c520,0x1146e7b20188080],[3,6,10,14,18,42,38,30,26,700,1956,1720,1072,2084,1928,21,1856],[]),
(0x93c0c0007e040fb0001f07c3e3e7df0000,[0x1040c839e431460,0x21443005ee8b200,0x20dc50044f8c180,0x49d065818d8bd40,0x49d6833dac8a800],[3,6,10,14,18,42,34,30,26,700,1720,1928,1200,2088,21,2100],[]),
(0x903ec00041f5f02003e007c3e3e7df0000,[0x880c695e332c80,0x208a30058d8bd60,0x3a510601468bdc0,0x2904b005ed8b060,0x20d62785ac880a0],[3,6,10,14,18,38,34,30,26,688,2092,1544,1468,1344,2100],[]),
(0x9e00c00030f67800780f3c1e01e3cf7800,[0x5240f6916360440,0x10daa0808f8c120,0x3a18e015708bcc0,0x300e56204e83d60,0x418a75b20f8b800,0x204624be0a68220],[3,6,10,14,46,38,1572,30,26,22,572,1940,1844,61,1924,2068,1592,576,1964],[]),
(0x1c00e0005e010f80f81f7803e3e7df0000,[0x44f72a0430ca0,0x28c44785c08c140,0x498e8681eb8c180,0x31d2c781a88c160],[3,6,10,14,18,34,30,26,1216,1212,1944,2108,1340,1720,2100,1840,680],[]),
(0xa600b0010f0007987b0f3c1e01e3cf7800,[0x1002e7aa0359120,0x20c4e7a60088540,0x10030510a333dc0,0x31d0c281ab8be00,0x1892e081508bc80,0x204624aa0f8b800,0x3150d831e788160],[3,6,10,14,46,38,30,26,22,576,1700,2052,1084,1940,1336,1588,1924,2080],[]),
(0xa0e0b00100f1c01f83f003c1e1e3cf7800,[0x81a222df028d80,0x1102362de08b600,0x29cca03e2973500,0x20d820360f8ac20,0x425ca31e0f880a0,0x5240831e0f0b8a0,0x190226360b78220],[3,6,10,14,46,38,34,26,22,572,1836,1924,948,2080,1684,952,576,1708,1952],[]),
(0xa01eb0010f0180187b0f3c1e01e3cf7800,[0x1040f729a329120,0x18881525ae8bc00,0x398a862de08b600,0x1114303dcd8a420,0x299883816f8c1a0,0x300b03a12b53d80,0x41d6d3162f64000],[3,6,10,14,46,38,30,26,22,564,2084,1668,1084,1836,1940,568,17,1708,61],[]),
(0xa600b0003e067000f81f07c3e3e7df0000,[0x880d80dee49480,0x1888f704ad8c000,0x20cad081c28c1e0,0x44e7960458da0,0x18890785c62b400,0x419874820f8ad40,0x3212061d507c560],[3,6,10,14,18,46,26,30,38,1332,2072,1084,1944,1836,65,1720,21,704],[])]

set_option maxRecDepth 9999 in
private def dg4_17_1 : Ds := [
(0x8f00e0006700c78c780f03ce0e03cf7800,[0x4810f7094458460,0x20869081c88c1e0,0x399656b1f08a800,0x10030490a333dc0,0x31daa2818f8c160,0x8810410a363dc0,0x188244020f8b920],[3,6,10,14,50,42,34,1440,26,22,956,1940,1840,2068,1208,576],[]),
(0xa1c0b0003e078000f81f07c3e3e7df0000,[0x804f815a433860,0x214430820d8b9e0,0x1002e78e04595a0,0x31d0c782295b540,0x209cd180af8c020,0x320e0525ec6c560,0x31c08625f16a960],[3,6,10,14,18,46,26,30,38,1076,1688,704,2084,21,1084,1956],[]),
(0x93c098011e040fb0001f07c3e3e7df0000,[0x981239f030ca0,0x28870600818bdc0,0x325076818a8bd60,0x80706088a2bdc0,0x3a0065a9f163520],[3,6,10,14,18,42,26,30,34,1200,1560,704,2100,21],[]),
(0x3800cc008e000f80fbe007c3e3e7df0000,[0x1040f2920b33860,0x112050806b8b9e0,0x3a0d06a9e98b000,0x29163139f088020,0x419506012f8b4e0,0x41d8602a307b520,0x1156303dd088480,0x31d4c8022f6a500],[3,6,10,14,18,38,26,30,1088,1460,1084,1828,1456,1344,684,1596,21],[]),
(0x3300d80087000780798f63ce0e03cf7800,[0x880f222092b860,0x20c4e7860888120,0x29cd06a9e08b160,0x20c48801218bdc0,0x31c055b5f183140,0x44e7a20951060],[3,6,10,14,42,34,26,22,956,1832,1940,1984,1696,1200,1464,1844,544],[]),
(0x30c0d8001e000fbc001f07c3e3e7df0000,[0x101e12320e41460,0x20865041818bdc0,0xa0123dcc51460,0x81821bdd0690a0,0x1948e7b20288400,0x4a00752df1341a0,0x60c2f714e430800,0x208b0639e088460],[3,6,10,14,18,42,26,34,1216,2088,1560,1464,1840,1944,49,2080,21,1844,944,61,696],[]),
(0x1e00cc008e020f80f8e007c3e3e7df0000,[0x880f1960433960,0x190455820e8bc20,0x82e78d7049480,0x31d005260d7c580,0x10ca40bdc08c160,0x3a0c0525ed84580,0x3a0064b5f183140],[3,6,10,14,18,38,26,30,1088,1444,1084,1456,1324,1944,21,1596,704,1468],[]),
(0xa00eb8011c001c01f83f0fc7e7efc00000,[0x21a762df00a540,0x49da85b1f088140,0x8de2215ae880c0,0x5b2095022d438e0,0x3148078e0174440,0x381a952df040580,0x8c4603e24734a0,0x31480088ee83c60,0x18820291a653dc0,0x290ce78e2280400,0x4a18d81d6f8a800,0x6296042607745a0],[3,6,10,18,22,46,42,34,30,1212,1832,1948,436,2064,1668,1216,440],[]),
(0x8f0081c1e000c78c780f03ce0e03cf7800,[0x4240f7114258460,0x20923039f08a020,0x5c24a20f28c80,0x314e052dcc845a0,0x10483022098b9e0,0x4a00f7054359440,0x2980762a1173560],[3,6,10,14,50,42,34,1440,26,22,952,1812,1968,2096,572,576,17,1192],[]),
(0x91c09c010e040fb8001f07c3e3e7df0000,[0x44e7960c49060,0x21462081ee8b200,0x1040c839e431460,0x5a40a41a11734e0,0x115c40806f8c180],[3,6,10,14,18,42,38,30,26,1464,1828,700],[]),
(0x3800cc008f0078007bf003c1e1e3cf7800,[0x300b0625e70a140,0x41ccc8014f8a4a0,0x19030681e28adc0,0x1888d785cb8c000,0x4906b8697ac40,0x886b801af8b880],[3,6,10,14,38,30,26,22,576,2084,1588,2052,1700,2108,1924,41,1328,1580,1336],[]),
(0x3300d8001f003833800f03c1e1e3cf7800,[0x10030691ee2b060,0x1888e0060d8bd80,0x31cab482088bd40,0x50165425c7834c0,0x1888d785cc8c000,0x398a852de08c120,0x3990b015308bd40],[3,6,10,14,42,34,26,22,1472,2088,1568,1212,1832,1952,1924,2104,1204,576,17,940],[]),
(0x2e00f00010f0079780f003de01e3cf7800,[0x44f592032b120,0x154e799b059d00,0x394c8039ea8c1a0,0x1888b785898c000,0x14f06b90c7a8c0,0x3990d795ca8c000,0x41cca281ee8c1a0],[3,6,10,14,30,26,22,1464,1840,1960,1588,1084,1592,1836],[]),
(0x7800f00001f00f9f03e007c3e3e7df0000,[0x19e74a02d14140,0x49d0a3020d8bdc0,0x208a30060c8bd60,0x11023595f180180,0x4a8076b9f181900],[3,6,10,14,18,62,26,30,34,38,54,46,1588,1836,1344,704],[]),
(0xc01e3c0130067800780f3c1e01e3cf7800,[0x2d9071d28514c0,0x3218703a0f8aca0,0x300ae82de70a180,0x29cc8581ec8ba00,0x8c04525f173440,0x8804525c37b1a0,0x20c02525d1785a0],[3,6,10,14,46,38,30,26,22,1324,568,1796,2100,57,1836,1088,33,1084,1572],[]),
(0x8780f0000c706399c33801c0e70e073b80,[0x4a80f714e4434c0,0x681d051564624c0,0x10d680058f8c0e0,0x1040f58ca8240e0,0x3154e011308bda0,0x1050062df049c60,0x41de01894b4c420,0x215a65260f8b800,0x215c05260f5b4c0],[3,6,10,18,22,30,54,38,46,1836,1060,1936,2052,1588,1308,65,61,832,828,2064,1924,1068,448],[]),
(0x50e09e0000f7078c00701c01e1e3cf7800,[0x52c106090448460,0x209630060f8a980,0x1040c511eb2c060,0x31ca04a18e7c5a0,0x314ed701e98b100,0x398054b5917b900,0x20c508a9e103160],[3,6,10,14,42,34,1192,26,22,1216,1556,2100,49,1576,944,1940,1592,45,1724,1472,1440,560],[]),
(0x2f00e60047003810780f1c01e1e3cf7800,[0x5ca80daf40880,0x4012b615476b8c0,0x209c30814f8b600,0x1040f6aa042b860,0x394c04a20c7c560,0x212c2adc76a8c0,0x394cb031e88c120,0x4240b734b133140,0x3940c7993142e00],[3,6,10,14,34,26,22,1208,1192,2096,1324,1460,2104,576,1468,1824],[]),
(0x3e00bc0100f0780780f003c1e1e3cf7800,[0x299c041d6f52600,0x9a120d904ade0,0x321c70154f8a600,0x1106d081eb8c180,0x110605b20d7c420,0x1a0541c2913dc0,0x6016d105444b860,0x41cce016098bd40,0x20c22635f180160],[3,6,10,14,46,38,30,26,22,1592,1332,576,2104,1084,65],[]),
(0x7c00f8001e00f000f81f07c3e3e7df0000,[0x101e128cce3c080,0x188850060d8bdc0,0x80a26ba0a79060,0x4a0c762e1178140,0x5a2215505b860,0x424e05b20a7c4c0,0x11065081af8ba00],[3,6,10,14,18,62,26,30,34,54,46,42,1212,1832,1588,704],[]),
(0xa0e03e01c0f1c003807003c1e1e3cf7800,[0x6020b2090d50460,0x189840060f8ada0,0x44d831eb28c80,0x1102362de08b600,0x39406429f16b920,0x2925820eb33980],[3,6,10,14,46,38,34,1324,26,22,948,1684,2104,572,576,1568],[]),
(0x38e0b1c100f1c01c038003c1e1e3cf7800,[0x29807439a962d40,0x89a0191702b1e0,0x191a2005908ade0,0x29dc03314d44560,0x42920399ee844a0,0x190405b2017c5a0,0x62c0d29c510b8c0,0x5b1a03144e184e0,0x190416820b8bd80],[3,6,10,14,46,38,34,26,22,1592,948,1972,1340,1540,576,1688,1836],[]),
(0x7e00fc0000f0078078f03c1e01e3cf7800,[0x8814adec80d40,0x314e0731e9821a0,0x10c24525f180160,0x3a0a6639f1801a0,0x6818e2a1265bce0,0x41cc57360c7c400,0x29cc083dc26a020,0x639a03a126544a0,0x188808852f52e00,0x6340e0a4cb39540,0x2990089db0639e0],[3,6,10,14,62,54,50,42,38,30,26,22,65,1828,45,57,2052,2068],[0x8c1ee6b16a4a0e62906208003a07e01]),
(0x701ee03c7003803800f03c1e01e3cf7800,[0x10403491ca6b160,0x6b80c31488184e0,0x41cc57360c7c400,0x104608b92c511a0,0x5a92020e027c420,0x4436354e5bc80,0x7340c10cc139480],[3,6,10,14,62,54,50,42,38,30,26,22,1796,33,65,1468,57,560,17],[0x8c1ee6b16a4a0e62906208003c0701f]),
(0x4530a46106038c33008701d0ec01c73b80,[0x810c789d020da0,0x681f0408cc38460,0x8d82035cf8a200,0x2a4803998a74560,0x31d6a025e58c080,0x200ae3ad8941940,0x10dac0820e8bd00,0x10470731e96a000,0x215467022b3a120,0x39960291e984540],[3,6,10,18,26,688,672,948,1688,1836,1960,1572,440,1964,1468,1952,1040,1600,1340,1712,1216],[]),
(0x2b030c1b00078007bc003c0e1e1cf3800,[0x820d1bd6463840,0x18a0e585e48b400,0x60e13d6433460,0x820e1ade443440,0x1046b7b9a48c000,0x3200c29e1153920,0x5e4189ab4c1c0,0x48b7b5d028c40,0x10464835cb8bc00,0x5e41b5cb3c040,0x1046d72de48c000,0x1046b7b5c48c000],[3,6,10,1600,1588,1580,2088,548,1952,1432,1820,2104,1984,1852,1704,57,1204,1428,1712,61,656,17,1960,1948,1824,1344,440],[])]

set_option maxRecDepth 9999 in
private def dg4_17_2 : Ds := [
(0x12c033018181e0003b1809c0e4e1d83b80,[0x5af19a0e22c40,0x1882f580cd8ba00,0x80cb189b063dc0,0x4ce6897038de0,0x2140a61df182500,0x81d030d6d409e0,0x1046b7b5c68c000,0x7820d704a622840,0x1046d73d608c0c0,0x29149401ec8c0e0],[3,6,10,18,704,700,692,1712,1832,1956,1440,796,2064,57,1852,1944,1088,1580,1436,65,61,824,1472,2088,440],[]),
(0x14c0306198003c0039e06600e0e1c73b80,[0x820b189ca23da0,0x1046d72dea8c000,0x81ea80dcb309a0,0x4a00f29db1830c0,0x10dca83d6d88020,0x104707b5c85a800,0x4a007291f134180,0x42410615f169880],[3,6,10,18,34,26,704,2080,1304,696,1212,1696,1816,1456,1952,41,1424,1972,53,1836,61,13,956,436],[]),
(0x19801e0198021c1038070e08e0ee073b80,[0x60e129e723460,0x1046a7b9a78c000,0x214cc581e88b920,0x2912c8196f44400,0x4ed729907ac40,0x310ab6022873d20,0x310a08ade973100],[3,6,10,18,22,832,828,824,1968,1324,2084,928,1808,1704,1336,1936,53,1588,29,956,944,2100,424,13],[]),
(0x53809b0103856020383841c700e1c73b80,[0x681f04888b28460,0x3148a602078bd00,0x1046f5a62d83800,0x430e03152474540,0x1844d72e097c400,0x10da9005ee8c160,0x1047072dea6a400,0x8d2b7b5d088800,0x520ec291c68ac00],[3,6,10,18,22,30,820,1068,1436,1968,1956,1180,1344,1448,1680,1204,444,25,45,1472,440,1324,796,57],[]),
(0xb00e87006383e03e000701c7070e073b80,[0xc413b9e86b120,0x6b1e0104ce29060,0x10c0e41db160520,0x8c0e389a863d20,0x635e0188ce2c420,0x4a0ea18a015b800,0x49d001896e54420,0x310055a9916be00],[3,6,10,18,22,50,42,34,30,444,1960,2104,1924,45,61,412,53,13,832],[]),
(0xb00e1f01e380e00e000701c7070e073b80,[0x31af59424128c0,0x22960298ec441a0,0x188204a1a7645c0,0x58150694e643080,0x2998b201b08bd40,0x4a0e010e015c5c0,0x231a02984b0bd40,0x6b1e02902a144c0,0x52e00314ed4c480,0x28164330ef829a0],[3,6,10,18,22,50,42,1456,34,30,1436,432,1668,61,1708,1852,1856],[]),
(0x4c70e01c1c031c31c00701c7e7efc00000,[0x700c41856c51440,0x11c53284f18560,0x6b2001052e41c60,0x3148e1896154400,0x44e191a5640c0,0x6b20010d2e44420,0x29006185517b840,0x214ce101435bc20,0x424e08bdaa64160,0x52de02992e3c480],[3,6,10,18,22,50,42,34,30,1720,1984,37,45,25,828,400,13,53],[]),
(0x7e00fc03f003f83f87f03c1e1e0000000,[0x20c41282077b8c0,0x808283ceb28dc0,0x1888031e01744a0,0x10c2473cf128200,0x14c7089434a080,0x298e0191024c420],[3,6,10,14,62,58,50,46,38,34,26,22,29,928,17,65],[0x8c1ee6b16a4a0e62906208003e000ff,0x89cc55250d62e0f7106208003e1c01f]),
(0xc380181d8380e38e39f87e000000073b80,[0x18853be096b100,0x4a0e1315c413c00,0x8613b96882920,0x1882e4a16754400,0x3a12033dc41c4a0,0x46e389495c100,0x214c03a60f64500,0x6b2003156f54480,0x10c0e828f140560],[3,6,10,18,22,50,42,34,30,1168,832,2052,1852,2064,13,65,45,37,25],[]),
(0x9186cc0043346621830c30d8660c0c61b0,[0x41d80785cb20c40,0x101e12ad8d41cc0,0x41de01916e14580,0x181847251079d40,0x1056041dac2c5e0,0x20d804a9f03c5c0,0x1d0c5bc8170c40,0x20dc03a20f54580,0x315a01052f84560,0x4aa00190cc2c5c0,0x1900c525f1441c0],[3,6,38,14,30,22,828,304,1572,2092,576,1844,1932,1080,17,33,25,9,1540],[]),
(0x206630cccf066018030003c1e1e3cc6000,[0x41d302ad4c79800,0x804b3146723580,0x104033148b73580,0x880b2987123580,0x41c055b131540c0,0x4814f315c783500,0x5240d419f171ca0,0x20c10131d178560,0x3a01052591595e0,0x1040d190d12adc0,0x880d60cd12ac80],[3,6,46,14,38,30,22,1600,17,41,1336,53,1684,2092,65,1332,25,2104,1676,49,2084,312],[]),
(0x6066c0ccf0078000780f3c1e01e3cc6000,[0x2dec3a126540a0,0x299a03a04c0b960,0x600eb83caa32120,0x481ea20d825c020,0x4a8607c02c11160,0x734a01050439860,0x105a020caa33920,0x314e0735825a020,0x83ce0735845a060,0x73405104f140cc0,0x41c065b1b173ca0,0x1900a089f183520,0x104808b54648dc0,0x7c00c524f140d60,0x4a8608c02c111e0,0x62c09315e251c20,0x299a089c2c13900,0x5b01041d31515e0,0x41c0f7356461460,0x52560316027b020,0x2980d3a031131c0,0x1040d190b1325c0,0x4a80f1919158600,0x89c088ca933480,0x5b11103cc929e00],[3,6,14,22,62,54,46,38,30,57,41,9,25,17,49,65,33],[0x8a0e62c1ee6906c5882a48004000a23,0x8a9283c1ee698ac5906208004200a27,0x8a9283b9b079062098ac58004200a63,0x8b16a4c1ee6a0e62906208004400a67,0x890662b9a20a9307a0ec58004200e23,0x8a0e41c1e62b16e6a92208004400e27,0x890662882e6a0ec5a93078004201a23,0x8a0e4198b07a9220b16e68004401a63,0x8a92c598a20a0f07906e68004401e23,0x8b9ac5a0e20c1e41a9262800400a089,0x8b9ac5a9241c1e6288283800420a099,0x8b9ac5906a488283c1e62800420a189,0x8c1e20a9262b9a41b1683800420e089,0x8c1e20b1683b9a4198aa4800440e099,0x8c1e20a0ec598aa4b9a41800440e189,0x88830790683b9aa4b1662800421a089,0x888307906a4b9ac598a83800441a099,0x888307a924198a83b9ac5800441a189]),
(0x1b801c3130c66001e0303c060060c319b0,[0x601623b92f52020,0x804e6c165629e0,0x314087b8911c0e0,0x14cf41e0c691c0,0x41c6e4accc29000,0x20c0a3153059da0,0x31404835113bc60,0x62c0e509113a420,0x1040c6a9f174120,0x298033a1b183c80,0x31600191c77c5a0,0x1040e6c1915a9e0],[3,6,30,14,22,1084,1060,2060,320,1204,2104,1836,33,1948,576,1420,1724,17,312,25,9,308,1180],[]),
(0x1b801c0d303660118030030181e3cf7800,[0x1808e6c165605e0,0x1d0a62ca133920,0x20c1062de26b820,0x701e341e0b21580,0x280d04a9c179da0,0x880b8113163460,0x298074a9f173500,0x1002920d4c6c160,0x2980e4aa087b4e0,0x20c208c16f609a0,0x104035b1b182480,0x41c067b931530a0,0x41dc56022932de0],[3,6,30,14,22,2104,1448,1204,1968,1344,1836,1724,1572,33,17,25,53,9,41],[]),
(0x6618f030003001998330301801e3cf7800,[0x314ef6a50a83800,0xc896b82512d40,0x48141735e311480,0x3140e4a8f143da0,0x525c0890c22b460,0x20d69105ca6b000,0x41da08b0d02b960,0x19009105b173140,0x1808c7342712960,0x3a010315915b5e0,0x62c80889d068c20],[3,6,54,14,46,38,30,22,1332,1836,57,1828,49,316,65,41,1068,1812,33,17,1588,9,1600],[]),
(0x6618303c033019998330301801e3cc6000,[0x20dac485c25a800,0x62c606b848090e0,0x20d69105ca6b000,0x1900c105b172960,0x1900d4a991585c0,0x50069089c6690a0,0xc815b13053440,0x381e9819a1720a0,0x52480889c668c20,0x7340f20d0a3ad20,0x62da08a070238e0,0x1052089870228a0],[3,6,54,14,46,38,30,22,300,1828,276,9,1852,1836,25,41,1332,57,49,1540,33,17],[0x8c1ee6b16a4a0e6290620800460181f,0x8be0c5b9a20a0e62906a48004606619]),
(0xf80000cc00f1860783c00cc661e3cc6000,[0x20d89105f052c00,0x29e720dd043120,0x20ef3152d541c0,0x401c9315f0534e0,0x80506946722cc0,0x3a0107a4b133940,0x4814f3a08d641c0,0x88106947122cc0,0x5627b0a333480,0x190107a4510b140,0x73e2c3a5a05a140,0x5b40c305d179440,0x280cb41c2d141c0,0x5802d20caf30980,0x20c105893153020,0x88046ae1119980],[3,6,38,14,30,22,1972,1712,57,45,1592,53,1836,61,1468,49,9,33,1344],[0x8c1ee6b16a4a0e6290620800480f801]),
(0x181e3c30cf07e00000000cc661e3cc6000,[0x5b0604a828110e0,0x41cb05a4ca7b000,0x20c2e5a44a6b000,0x880562db1790c0,0x1056d20cce2b000,0x1900c4a8510b960,0x104ad58cc47b000,0x3a010615514acc0,0x314ef5850283000,0x104067359158de0,0x3156f1050d3b000,0x3a010315514ade0,0x1040d190d12b1c0],[3,6,46,14,38,30,22,812,1540,300,9,25,1336,1852,1556,49,33,1856],[0x8c1ee6b16a4a0e62906208004a01867]),
(0x28660ccc30f1861f83c0000001e3cc6000,[0x314ed4850272800,0x104ab48cc46a800,0x3012541c2d129c0,0x20c0c525e25c020,0x29808525b1708e0,0x880552571690c0,0x3152d1050b3a800,0x190101259178540,0x1052b20ccc2a800,0x5b40c309d179420,0x15106b94b49cc0,0x3a00e316117a9a0,0x20c105b151485e0,0x6940662d023b820,0x5627b0a333480],[3,6,38,14,30,22,308,812,53,572,25,1428,17,1724,41,1084,45,2104],[0x8c1ee6b16a4a0e62906208004c02867]),
(0xa198840c4f009987990f33d800000c6000,[0x41de520d6133400,0x314f07ac4a0a000,0x20c2d4b90c38800,0x1de8634c32ac80,0x522540851b8c0,0x3a003089f169480,0x41c2f3148b18800,0x10408814913a4c0,0x20c0d41dd1609e0,0x41c025987123ca0,0x20cee7b44c0a000,0x1900d4b91178980,0x314107ac3111d40,0x104e920cce2a000,0x29802540f142d20,0x5bc0a299b061d20],[3,6,30,14,22,828,548,1164,17,1940,1932,25,804,1172,1572,1192,9,2092],[]),
(0x3c0eb8e01c70fc0e01c070000000073b80,[0x501677186513080,0x400e1311e91c0a0,0x5300b315b10b880,0x1882a4a1a75bc00,0x62d44189c12b400,0x10c0149db15bd00,0x10c2052ded44580,0x41c09291f10c0c0,0x62d408b825134c0,0x49d00314501c480,0x189e76852a44400,0x316077112a44400],[3,6,10,18,22,46,42,808,1540,34,30,412,1168,1552,49,796,424,37,1156,25,13],[0x8c1ee6a0ec315641a84148004e00493]),
(0xb60c2c0303606099a030f0181efc00000,[0x104b04b48a19800,0x182043b02b13dc0,0xc8c105cf59600,0x280c820d2e68560,0x10026534891c0a0,0x20c050897173cc0,0x500ef6a58282020,0x82a20d30695e0,0x180866382514160,0x3142b6a48818800,0x3146d5b84809000,0x83c0c1115138460,0x104af6a48a19800,0x1916e7b0d02c400,0x3146972c4809000,0x2980b6a0911b920,0x1900e3161160960,0x88104b49179540,0x20c105b83179980,0x3142e4b48818800],[3,6,22,14,2104,2100,1468,1720,37,1856,1196,1956,25,45,9,17,53,1568,952],[0x8c1ee6b16a4a0e6290620800500007f])]

set_option maxRecDepth 9999 in
private def dg4_17_3 : Ds := [
(0xd18050c12050853051054c18026b0360a0,[0x1008a4bd6183860,0x80089508c11ade0,0x2006f8250251820,0x7010c599e5391a0,0x580d0711a22a120,0x6010f68dc139940,0x400ee6ade6628a0,0x3810e6ade5628c0,0x800cb491a228dc0,0x781c8490e3608c0,0x600a7338286a560,0x680d060d612a120,0x3810f6a9c162c60,0x400ef6a9c362c20,0x5016780901690a0,0x601c8498e379480,0x101ee51d2b20500,0x781c748901610a0,0x581a8818e451460,0x7010f5918239940,0x681678150151840,0x481c5788c1610e0,0x300b0625636b820,0x68168818e351480,0x80166510a368900,0x7810e5118238d60,0x70188498e479460,0x800cd48d6129180,0x280d0725a25b080,0x701874950279820,0x80165508c1690e0,0x300b0725a45b040,0x48203104cf21540,0x3810f5a98273480,0x3d4140c4c391a0,0x280d0625616b860,0x601c74950179840,0x581a78150251820,0x50168810e3688c0,0x481c6790a360900],[3,65,61,41,5,9,37,17,45,21,13,57,53,49,33,29,25],[0x8c1ee6b16a4a0e629062080052000a7,0x8c1ee6b16a49d053082418005200159,0x8c1ec5a0a21b8e66a48150005200c85,0x8c1ec5a0a219dcd3054920005200d11,0x8c1ee69cc31218b2914908005201223,0x8c1ee69cc3131055a42450005201249,0x8c1e82b1621b8e66912a08005202483,0x8c1e82b16219dcd3282448005202509,0x8c10c13cab1b8e90988d500052028a1,0x8c10c13cab19dc14b54620005202941,0x8c1ee6b16a4a0e62906208005402d81,0x8a54829cd07adae610430800520300b,0x8a50a29e067ada2091c360005203061,0x8b0446ac6174146424af380054030a3,0x8b0446ac6172a0833ce928005403149,0x8a1303954f3082b691c360005203181,0x8c1e7339a31218b2a88148005204225,0x8c1e7339a3131055852a20005204251,0x8a547320b07adae6088118005204815,0x8a507828a67ada20b88c18005204861,0x8b82d20d626414641527780054048a5,0x8b82d20d6262a0831de548005404951,0x8a125540ef3082b6b88c18005204981,0x88d6578988838e90988d500052050a1,0x88d657898881dc14b54620005205141,0x8be0d72d89518a838c8110005405261,0x8a4eb1b48f2a1468398208005208207,0x8a4eb1b48f2a9103082e60005208219,0x8a4e8828c57ada41b84c0800520840b,0x8a4ea322057ada4189c160005208415,0x8b9a31048b64149798a838005408487,0x8b9a31048b62a0f4a0e628005408519,0x8a0b07a547308241adcd60005208581,0x88c4b6150f838e66912a08005209083,0x88c4b6150f81dcd3282448005209109,0x8bdb072d2c518a410d013800540920b,0x88c4542d8f838e66a4815000520c085,0x88c4542d8f81dcd305492000520c111,0x8bdab4c1cc518a4120670800540c215,0x8a5ab7a9cc820e4118650800540d181,0x88c4541cc40b96c6a5f05000520d201,0x89d265410f2906b6b84c0800521020b,0x89d304194f2906b689c160005210215,0x8b5c40886c5a5f0518a838005410227,0x8b5c40886c5bd2a820e628005410259,0x89cd07a548290620adcd60005210261,0x895e468d674a1468398208005210407,0x895e468d674a9103082e60005210419,0x8886d718ef8218b2a88148005210825,0x8886d718ef831055852a20005210851,0x8b5ee8256a610462a06708005410c15,0x888663b5cf8218b2914908005212023,0x888663b5cf831055a42450005212049,0x8b5e95ba0a6104628d013800541240b,0x8b52f5b9506104838cc128005412861,0x888663a0a1231ae5a5f050005212c01])]

set_option maxRecDepth 9999 in
private def dg4_18_0 : Ds := [
(0x1ff01fe03fc0ff07f87f8ff3fdfe000000000,[0x73db15b20990140,0x6b1697c40a0c1c0],[71,3,6,10,14,18,22,26,30,38,42,46,50,54,58,62,65],[0x128c1ee6b16a4a0e6290620800001fe01]),
(0x1800100fefe0007f03f83f87f1fcfefe0000000,[0x218e50062f90860,0x20c4179a2541c00,0x7354c9261102160],[71,3,2180,6,10,14,18,22,26,34,38,42,46,50,54,29],[]),
(0x1c0013f0001fc07f03f83f87f1fcfefe0000000,[0x398a480a2190c00,0x20c4181a2541c00,0x6a14902e4e8b1e0],[71,3,2208,34,38,42,46,50,58,26,22,18,14,10,6,2180],[]),
(0x1e0011f0001fc07f03f83f87f1fcfefe0000000,[0x398a480a2190c00,0x8c0229a1169c80,0x20c4181a2541c00,0x6216a736408bd20],[71,3,2208,34,38,42,46,58,54,26,22,18,14,10,6,29],[]),
(0x10f01f00001fc07f03f83f87f1fcfefe0000000,[0x398a480a2190c00,0x208608960741820,0x5a54863e0e901a0,0x4a90b6b81283d80],[71,3,58,54,50,2224,42,38,34,26,22,18,14,10,6,29],[]),
(0x11f01e00001fc07f03f83f87f1fcfefe0000000,[0x1860229011418e0,0x398a40422290460,0x4b14b6ba0f90100,0x4a90b6b81283d80],[71,3,58,54,2228,46,42,38,34,26,22,18,14,10,6,29],[]),
(0x13f01c00001fc07f03f83f87f1fcfefe0000000,[0x290e600e3090440,0x1888089e01494c0,0x6354972e0f90100,0x6b1cb501f092120],[71,3,58,2232,6,10,14,18,22,26,38,42,46,50],[]),
(0x100ff8000fe0007f03f83f87f1fcfefe0000000,[0x6b1cb5023092120,0x52c084b2110b9a0,0x9486101f091c60],[71,3,54,50,46,42,38,34,2088,65,2236,6,10,14,18,22],[]),
(0x1e001007e00fcfc07e001f83f0fc7e7efc00000,[0x4ad8a4422091de0,0x3a50062c500c540,0x1948203626905c0],[71,3,62,54,6,10,14,18,22,2180,46,42,38,34,30,2204],[]),
(0x1f0010f801f0003f01f81f83f0fc7e7efc00000,[0x601cd4a1ea81d60,0x4a90b6822e91d80,0x29a0408df190040,0x18451810e5400c0],[71,3,62,54,50,42,38,34,30,22,18,14,10,6],[]),
(0x1f801003e007c01f1f01f03e007c3e3e7df0000,[0x2dac20dc2784a0,0x7020f42969618e0,0x290436343288160,0x5250f39a4e84400,0x188202910b3c580,0x184a26ae2091180],[71,3,62,58,6,10,14,18,65,50,46,38,34,30,26,53],[]),
(0x40ffc00001fdf8003f83f87f1fcfefe0000000,[0x80622920e418e0,0x3148710061941c0,0x52d8f8222d92400],[71,3,50,46,42,38,34,26,22,18,14,10,6,29,2060,960,2236],[]),
(0x100ffc00001fdf8003f83f87f1fcfefe0000000,[0x80622920e418e0,0x3148710061941c0,0x4a90b8b41283d80],[71,3,50,46,42,38,34,26,22,18,14,10,6],[]),
(0x607fe00000fcfc07e001f83f0fc7e7efc00000,[0x3a1307c40a0b160,0x62d4f4a22794000,0x188a47360690020,0x194c47340280640],[71,3,54,46,42,38,34,30,22,18,14,10,6,832,2052,2236,1972,49],[]),
(0x1007fe00000fcfc07e001f83f0fc7e7efc00000,[0x180416ba06390a0,0x29070688c193800,0x5a54c01e3093d00,0x30c8e805a590040],[71,3,54,2228,6,10,14,18,22,46,42,38,34,30],[]),
(0x7f81f0001f0003f01f81f83f0fc7e7efc00000,[0x18820792063c4a0,0x20cd1008a1941e0,0x10c202c1e664480,0x524eb63412821c0],[71,3,54,50,6,10,14,18,22,42,38,34,30,25],[]),
(0x10f81f0001f0003f01f81f83f0fc7e7efc00000,[0x10c208920f398a0,0x20cd1008a1941e0,0x4acea6ba0c90100,0x52d09734f280180],[71,3,54,50,2224,42,38,34,30,22,18,14,10,6,25],[]),
(0x7f818780f00003f01f81f83f0fc7e7efc00000,[0x8de23441039480,0x19a24088a0941e0,0x88608be0661480,0x731a09216a81d20],[71,3,54,50,46,38,34,30,22,18,14,10,6],[]),
(0x80ffe0003e0007f03f83f87f1fcfefe0000000,[0x80622920f418e0,0x11ca021861849e0,0x6296e4a22d94000,0x524085b031141c0],[71,3,54,46,42,38,34,26,22,18,14,10,6,2240,2056,1972],[]),
(0x100ffe0003e0007f03f83f87f1fcfefe0000000,[0x80622920f418e0,0x398af8088190c00,0x6250a6ae11901c0,0x5b10a8b41283920],[71,3,54,2236,6,10,14,18,22,26,46,42,38,34,2080,1972,29],[]),
(0x307ff00000fc03f3e03e003f0fc7e7efc00000,[0x1040c80da6710a0,0x29070608c193400,0x88606960639180,0x3148d8098190c00,0x4a971021c793e00],[71,3,58,50,6,10,14,18,22,42,38,34,30,1968,832,25],[]),
(0x1007ff00000fc03f3e03e003f0fc7e7efc00000,[0x44d8198470ca0,0x214c3081a293200,0x88606960639180,0x428e97ba4084560,0x4296093cee84520],[71,3,58,50,2224,42,38,34,30,22,18,14,10,6,2076,25],[]),
(0x383ff800007c01f1f01f03e007c3e3e7df0000,[0x2dac20dc2784a0,0x4a9d131df090100,0x10c855b60c90400,0x31d307c40a0b900,0x190226b0ab84800],[71,3,58,50,46,38,34,30,26,18,14,10,6,1964,704,41],[]),
(0x1003ff800007c01f1f01f03e007c3e3e7df0000,[0x2dac20dc2784a0,0x525e831e3093800,0x3a0c08aa0f0a5c0,0x208235824d81580,0x190226b0ab84800],[71,3,58,2220,46,50,38,34,30,26,18,14,10,6,41,1720],[]),
(0x80fff0001e0007f03f83f87f1fcfefe0000000,[0x80622920f418e0,0x31490188e193c00,0x4a16a6ba0c90220,0x398af8088190c00,0x4a90c8ac126c1c0],[71,3,54,50,2240,42,38,34,2080,1968,26,22,18,14,10,6,29],[])]

set_option maxRecDepth 9999 in
private def dg4_18_1 : Ds := [
(0x100fff0001e0007f03f83f87f1fcfefe0000000,[0x80622920f418e0,0x29c90784c090860,0x4a16a6ba0c90220,0x635d14ade890140],[71,3,54,50,2236,42,38,34,2080,1968,26,22,18,14,10,6],[]),
(0xc07ff8000f003c001f81f83f0fc7e7efc00000,[0x5b5808a5ca79d00,0x5250d3822c94160,0x3148f809c190c00,0x20c307190538800,0x8c80915d079840],[71,3,58,50,46,38,34,30,1964,22,18,14,10,6,2052,2240],[]),
(0x1c3ffc00007c01f00f8f01e07803e3e7df0000,[0x52c0c20da578440,0x6b9e08a149598e0,0x20d650899092800,0x425d101df0934c0,0x41cc06ba09145e0,0x2904362e4a80400],[71,3,58,54,6,10,14,18,46,42,1960,34,30,26,704],[]),
(0x3ff03fe07fc1ff0ff8ff9ff7fc00000000000,[0x41526088e090c80,0x290403982352120],[71,3,6,10,14,18,22,26,30,34,42,46,50,54,58,62,37],[0x128c1ee6b16a4a0e629062080002003ff]),
(0x7e017e00fc0000f0078078f03c1e01e3cf7800,[0x298e86022d83dc0,0x298e08c1816a1e0,0x41cc08c1cf648a0,0x204430262b83d40,0x20c408856f54a00,0x3a0c573220849a0,0x20c4183d5248220],[71,3,62,6,10,14,54,50,42,38,30,26,22,57,2180,2196],[]),
(0x701f701ee03c7003803800f03c1e01e3cf7800,[0x299076020e8bda0,0x88606b145591c0,0x20c417356c4c800,0x8c402316e525a0,0x31d00915ed845c0,0x525720920388040,0x41cc583db260220],[71,3,62,6,10,14,54,50,42,38,30,26,22,17,1812,2212,45,57],[]),
(0xff07e00fc03f003f83f87f03c1e1e0000000,[0x62db10220a7b920,0x80627c0eb311c0,0x20c22838d2281e0,0x20c41282077b8c0,0x635717c152481c0,0x31cb208d2240080,0x425408b4eb2c980],[71,3,62,58,6,10,14,50,46,38,34,26,22,17,29,65],[]),
(0xaa01066608ccc3c41e0618c33319860c0001b0,[0x6016680d2453ca0,0x71d02782290c1a0,0x704403a14f4c5a0,0x2980a20d3112d80,0x514c90898e5c400,0x1916083ca8330e0,0x8006f3a16e611a0,0x2542615a672c20,0x83c0472172634e0,0x6b808505f282440,0x35c8509e782420,0x50820915c66c520,0x41c01811b113c60,0x6156a2181148e40,0x1040572131334e0,0x704403a1504c5a0,0x811f238d9158100,0x83c036a1925b8e0,0x19007615f182cc0,0x5b080915e980cc0,0x3a1f203461241c0,0x3a1d16861218040,0x880e19d3169500],[71,3,30,22,2216,14,6,2240,2232,2224,33,25,17,9,61,53,45,2196,1336],[0x128c1ee6b16a4a0e629062080004000ab,0xa4ca307b9ac5a0e6290620800060aa01,0x128c1ee6b16a4a0e6290620800080d201,0x128b9b07a92c5a0e62882418000812c01,0x128c1ee6b16a4a0e62906208000a15401]),
(0xa807019e0330cf047818630c30d860000f7800,[0x7254d20e017c400,0x29810431f14ace0,0x7006f5343011120,0x614cb41e017c400,0x1040e41de46ac60,0x1046b7350f39000,0x801ea619a572d20,0x3d6d3144a0b200,0x6b8048283213d20,0x62c0f4185209ca0,0x880819172634e0,0x41d80104c42ac60,0x104087ac923b580,0x44b734f0611e0,0x3160958227531e0,0x299917c0ea42e40,0x3160962d478bc00,0x315809220b7c4e0],[71,3,38,30,2224,22,14,6,2232,1940,61,9,1956,25,41,45,53,2204],[0xc5ca307b9aa4a0e62906208000c0a807,0x128c1ee6b16a4a0e62906208000e0d007]),
(0xa067061e0c303f01e0199b33000001e3cc6000,[0x14e65bd2d52200,0x314ef4850282800,0x300a97c04753500,0x1002f20ccd2a5c0,0x62dcd3c0801c5e0,0x1052d20cce2a800,0x681cf1b02b11200,0x72d8d20e017c400,0x104ad48cc47a800,0x1040a20cd22b520,0x3140f508f242420,0x7b40e315825c020,0x3152f1050d3a800,0x7c00c3a1b271560,0x280d0104ef429a0,0x104047b552199c0,0x41e5049620628c0],[71,3,46,38,6,30,22,14,9,53,17,25,1948,61,1708,49,33],[0xe6ca307b16a4a0e6290620800100a067]),
(0x181f6618303c033019998330301801e3cc6000,[0x8140641c510ade0,0x1802d4918e58940,0x7346062d48490e0,0x3a22f299c06ca00,0x79c08299d16a600,0x4624a986590a0,0x20c0a6b8520b120,0x2c0c08a04f0c8e0,0x190025b13253420,0x19009105b272d40,0x5b1d201c7023500],[71,3,54,46,6,38,30,22,14,1828,57,41,320,25,33],[]),
(0xf801f80000cc00f1860783c00cc661e3cc6000,[0x298023c1b15a020,0x41d257822d829c0,0x1808a5b20e489e0,0x4bc10629033b880,0x60c046ad424bc20,0x20e0c1054b4c400,0x29e341d9023920,0x190015257113200,0x701ed3a1865a4a0,0x25ea5b0e343880,0x1900c524525c1e0,0x41c0e4a8b26c1e0,0x106009148b1c4c0,0x190107a8520b120,0x2980d3a0520c1c0,0x20c027b2120a560,0x601eb20dc26a420,0x3140b41c4d0c1c0],[71,3,38,30,6,22,14,57,49,45,61,25,53,9,33],[0xc5ca307b9aa4a0e6290620800120f801]),
(0x1867181e3c30cf07e00000000cc661e3cc6000,[0x62c0720ca940540,0x280c75b1e980500,0x300a283d6161da0,0x2996f380500b100,0x4a80e41c7122e00,0x20c0a6b99158520,0x4a81020d113adc0,0x3a200925ec2c540,0x20d2e585428b000,0x20c0c4a8520b960,0x880d6147272cc0,0x3811062caa79920,0x314ef5850283000,0x880d31472231e0,0x104ad58cc47b000,0x20dc0929ac0c520,0x71060935424c420,0x3140f41c520b200],[71,3,46,38,6,30,22,14,9,17,25,49,33,2228,1976],[0xe6ca307b16a4a0e62906208001401867]),
(0x286728660ccc30f1861f83c0000001e3cc6000,[0x4a80341c5121a00,0x4aa003a066244a0,0x3a00a7c0b133920,0x4a272d4c499a0,0x3152d1050b3a800,0x381106b92c515e0,0x298074a9b270900,0x104ab48cc46a800,0x2980b41c4d0a9c0,0x41c097b8b133600,0x314ed4850272800,0x1040a190b232d20,0x6b80f32172614e0,0x581af105c329980,0x1040b20cd26a580,0x41c106b932515e0,0x3a010325d279540],[71,3,38,30,6,22,14,9,53,45,25,17,2224,41],[0xc5ca307b9aa4a0e62906208001602867]),
(0x1e013386ab3053331e0180c000c1860c0001b0,[0x71d046022a93460,0x688284822793d80,0x3160f52e2990c00,0x1814561e085b880,0x41d896814293820,0x48027795826acc0,0x50d70610ce28240,0x598a1480821a9e0,0x180e56282b12080],[71,3,30,2204,6,2180,22,2196,14,2188,1308,276,1028,780,284,772,1300,808,1548,560,804,1184,1856,2104,1972,1040,37,2236,304,544],[0x128c1ee6b16a4a0e629062080018000ab]),
(0x7f0b60c2c0303606099a030f0181efc00000,[0x104b04b48a19800,0x3142e4b48818800,0xc8b830c72b9e0,0x20c0c1056f71a00,0x3a80963db144160,0x314044382313560,0x1040f30d3251480,0x20c0c315eb805c0,0x72c0c30d1239480,0x1804453ccc28600,0x3c550435ee62640,0x7b01041c911ad40,0x89d0b525cf63640,0x20c0e7c0d228580,0x315cb6a0891c800,0x10409828d22b5e0,0x104af6a48a19800,0x6812a0890f39a00,0x2980b6a47270900],[71,3,22,14,6,2212,2100,1468,1720,37,9,1856,2076,1196,25,1956,1576,560,1548],[]),
(0xa7d18050c12050853051054c18026b0360a0,[0x80166510a368900,0x781c8490e3608c0,0x70188498e479460,0x68168818e351480,0x2470784c223140,0x201cb788ca424e0,0x31c63a12d2bd60,0x400ee6ade6628a0,0x806d4b14583cc0,0x1808f8250151840,0x38cb4950223200,0x7810c50dc1391a0,0x601c8498e379480,0x580d0711a22a120,0x400ef5a98473440,0x2450f339491ae40,0x380ad72c28608c0,0x8a06a335eb23240,0x3341060d712a120,0x31e808dcd3a540,0x5e71b04d52500,0x3450e1b16923640,0x5004f590283c1c0,0x581a8818e451460,0x4448a32ded1ba40,0x1c4904292d33e40,0x200d072c624a0a0,0x244cb1c1ca42640,0x50168810e3688c0,0x481c6790a360900,0x800c51a56169180,0x700e82ade6609a0,0x300b0725a45b040,0x2014f809091ac20,0x2dc811cca215e0,0x3810d7b16153860,0x280d0625616b860,0x3c2a48ce413200,0x8a06c23dae32a40,0x1c4cc225af44240,0x8988943a0c1ae40,0x34a0b491ae28e20,0x1c4c94320f23640,0x911e9545d012060],[71,3,2212,2236,2232,2228,2240,2224,2220,2216,33,25,17,13,65,53,45,41,61,57,49,37],[0x128c1ee6b16a4a0e62906208001a00159,0x128c1ee6b16a4a0e62906208001c00d11,0x128be0d72d89518a838c8110001c01249,0x128c1ec5b9aa4a0e628c8110001c02509,0x128c18e53d6d4a0e41186508001c02941,0x128c1ee6b16a4a0e62906208001e03149,0x128be0b635c9518a83906208001c04251,0x128a54d72d8f820e628c8110001e04951,0x128a5ab7a9cc820e41186508001c05141,0x128bd6d4c18e518a30a08710001c08219,0x128a5ab7a9cc820e41186508001e08519,0x128a54d72d8f820e628c8110001c09109,0x128a54b635cf820e62906208001c0c111,0x128b52e53d70610483986508001e10259,0x128a9cc825ab798a30a08710001c10419,0x128a92e6b170798a83906208001c10851,0x128a92c5b9b0798a838c8110001c12049]),
(0x2d81d18050c12050853051054c18026b0360a0,[0x82623104c0215e0,0x5008f809011ad20,0x3810f6a9c162c60,0x681063ac65629c0,0x49a2e8118028c40,0x6262678ca070480,0x14eb6344670500,0x581a78150251820,0x80166510a368900,0x781033b081539a0,0x72626790a060860,0x30e80b5c379540,0x49230788c01b820,0x481c5788c1610e0,0x48e30784c023040,0x7a62460c40704c0,0x4c583299f00ba40,0x8a44173e0c29240,0x49a2c80dc029020,0x31c63a12d2bd60,0x8a4ce190af64240,0x200d072c624a0a0,0x481c6790a360900,0x7a6226048070ca0,0x8262428860305c0,0x680d060d612a120,0x8a603104cf21640,0x62625784c070c40,0x8a4442c1e670640,0x4962c805c030860,0x25c52099033d60,0x826232848030980,0x72625788c061020,0x4c5ee1c84620580,0x8a58678ca470640,0x91581745a239920,0x939ec244e640920,0x149c57a56139220],[71,3,2180,65,21,9,57,45,25,37,17,29,41,33,61,53,49,13,5],[0x11941ee69cc31218b2914908001e01223,0x11941ee69cc3131055a42450001e01249,0x11941e7339a31218b2a88148001e04225,0x11941e7339a3131055852a20001e04251,0x128c1ee6b16a4a0e62906208002005261,0x11940ee1bccd121844ad4508001e08207,0x11940ee1bccd131092142b50001e08219,0x128c18f5b94d4a0e410cc12800200920b,0x128c18e53d6d4a0e4118650800200c215,0x119102541cc31358b7414978001e0d201,0x1191d246c10c1186b538af08001e1020b,0x1191d30411ac1186b515c178001e10215,0x128982f5890d4a8e470e0c28002010227,0x128982f5890d49d4e230a380002010259,0x1191c896c188118650b96f50001e10261])]

set_option maxRecDepth 9999 in
private def dg4_19_0 : Ds := [
(0x3fc0201ff01fe03fc0ff07f87f8ff3fdfe000000000,[0x41cc518a4199000,0x1102341ca0548c0,0x62dd14bd50981a0],[75,3,71,6,10,14,18,22,26,30,42,46,50,54],[]),
(0x7fe03ff03fe07fc1ff0ff8ff9ff7fc00000000000,[0x4a0e6208a198c00,0x1808532441620e0,0x73db102a509b160],[75,3,71,6,10,14,18,22,26,30,34,50,54,58],[]),
(0x156aa01066608ccc3c41e0618c3331986080001a0,[0x23163999f1048a0,0x440f16b8921be60,0x811eb38e4562000,0x2410c03e2b91c60,0x1d0e23c3010da0,0x441f2191b171e60,0x83d6800e476b080,0x524c5709815c800,0xd8483ca832ce0,0x24071598f240180,0x821cf392436c400,0x83c8b4018d90ce0,0x129267483103660,0x31583524818ac00,0x735e74890184800,0x60163515e682480,0x7220d38a417c400,0x20e0c3c4055a260,0x51989196415c400,0x7920c38e455a000,0x2980b1287320520,0x5b00452472794c0,0x93e0b7348962260,0x3c50120dc514260,0x3a2117903370060,0x509d20362698520,0x62cd22a9f320120,0x4802c2a9cb788c0],[75,3,71,2240,2232,2312,2224,2320,2216,2336,2328,2356,2196,5,2200,2360],[]),
(0x30cc166660788cf00c31e18663cc0020160c0001b0,[0x524617190c390a0,0x524e58088c1a020,0x2998e1257300540,0x910675263303900,0x20e4e4aa266a0a0,0x248ee00d4d4a220,0x440e24a9f304820,0x2988e9a80c68d20,0x1054c440c02a4e0,0x4a8f21046c22200,0x820ef1c8510a800,0x4aa643a0b230860],[43,3,39,30,22,1200,14,6,1352,1344,1336,61,1600,1968],[]),
(0x1a402aa01066608cc43c41e0618c33319860c0001b0,[0x41db0105d178240,0x71d0d106097c400,0x41db270a1198020,0x41e046be2393800,0x3cf0191cb6a180,0x20d72640b130260,0x89b272151980e0,0x20d603c0c82c9e0,0x2986b5324924400,0x89466a620938a0,0x944673160241020,0x2998b8913204c60,0x62c068112553c60,0x3164b8a86c20660,0x29a5120d4c0ae60,0x41e5380c2f14480],[75,3,71,30,22,2216,14,2348,6,2368,2356],[]),
(0x2a802aa01026608cc43c41e0618c33319860c0001b0,[0x6156680d3150080,0x3156c90d5102480,0x315325097198020,0x598ac0a48a1c800,0x480aa0898d599c0,0x10551499d2980a0,0x20d72619f1980a0,0x3a1f270462201a0,0x2986b5324924400,0x90c87315e142e20,0x680ee08a097a140,0x3a20f8901268e60,0x29a331914b0b240,0x20c2091caf34500,0x9ca2341caf30880],[75,3,71,30,22,2340,14,2216,6,2232,2356,25],[]),
(0x33c199861e0b3c030c786001c03b0d860000f7800,[0x5b1279148e1a8c0,0x4aa502ae2379980,0x3164a5b23303920,0x8254f20e418ac00,0x829245b0137c860,0x2c8ca881905b920,0x438f32982c13560,0x315cb41d3390180,0x20e67105805c100],[51,3,47,38,30,1464,22,14,6,1600,69,312],[]),
(0x1a00ea807019e03304f047818630c30d860000f7800,[0x6a54e20e017c800,0x298f00324f8a160,0x6b80f20e0252420,0x525b27121198060,0x104ed62c8f1a000,0x3a18b898520cca0,0x825ea615b1700c0,0x1911300a2d91c20,0x541266822f938a0,0x734048282313d20,0x2999159e1298100,0x4c0aa03e2d919c0,0x880c6b91338de0,0x191cd8a81212660,0x1040d20d737a1c0,0x3156c99e117c900],[75,3,71,38,30,2348,22,2224,14,6,1940,61,2368,1956],[]),
(0xc3c661807e0cf00033819d99b33000001e3cc6000,[0x6b86782d5249180,0x8c96f3958682000,0x62e036b9f304880,0x82d8f20e418b400,0x62e476b8138c100,0x1040a8947323cc0,0x44c99202b114e0,0x8805525f3890c0],[59,3,55,46,38,6,30,22,14,2220],[]),
(0x7c0001866181e3c30cf07e00004008cc661e3cc6000,[0x20d2e905428ac00,0x524e38024e5a220,0x4aa4b20cf340180,0x5c9893146750900,0x41e4a32c1349580,0x106462301328d60,0x104ad90cc47ac00,0x62c5299887184a0],[51,3,47,38,30,6,22,14],[]),
(0x303c1e1819e03f00c33e19c000000cc661e3cc6000,[0x20d30585426b000,0x4a8e3935905a1c0,0x3a13262da672800,0x8303147122de0,0x4a0ea8c98d581c0,0x41e5153413325c0,0x280cf41c520b220,0x6ba0f512538a460,0x18090105514ade0,0x880f298931b220,0x4a9b3938871c100],[59,3,55,46,38,6,30,22,14,1676,9,25,828,1940,2088],[]),
(0x140cc0666061e3c303f07e0019c33800001e3cc6000,[0x3002769530509e0,0x104ad48cc47a800,0x926206110a3ac60,0x4aa4b20cf340180,0x3a250525868ac00,0x62e513a09372600,0x92ce38312e52220,0x4a15391ccc28160,0x20e4b7453350180,0x381127c14e49620],[51,3,47,38,30,6,22,14],[]),
(0x1561e013386ab3053331e0180c000c186080001a0,[0x788c55a6618c800,0x7288c00e489c0e0,0x431ae4826a904e0,0x314645822a98600,0x599491964199000,0x892b2826f61cc0,0x41dcd5026988d80,0x190b05022b99cc0],[75,3,71,2352,2348,2180,2340,2336,2200,1552,648,656,1544,544,280,1300,2184,432,1036,2320,276,2312,536,808,160,1416,2192,2208,2328,172,2360,2236,2228,904],[0x2728c1ee6b16a4a0e62906208000000155]),
(0x2b200a7d18050c12050853051054c18026b0360a0,[0x83d431062924800,0x2004b7ba08524e0,0x735863962b44800,0x300b0625636b820,0x5a60428a2e34800,0x280d0625616b860,0x629e33862d44800,0x21e43b86b53040,0x91cab0b5ca13260,0x88d0f3314923660,0x7b5833862a44800,0x526031062f24800,0x62dc63962d44800,0x8a08b1a9cd33e60,0x4bdc26488104660,0x400ef6a9c362c20,0x3449044d2d1b960,0x28206125ae58480,0x19882b86b6a4e0,0x7adc438a2a44800,0x6a6032862c34800,0x2006f8250251820,0x890cb1c1ca42660,0xc8a93b20f13660,0x244c944e0f1adc0,0x2c82d1418b3a660,0x88c8943e0c32a60,0x94dee5092b884e0,0x4448a34ded1b960,0x2cdb06496931c20,0x98d2c845ed090c0,0x98550789a919e40,0x44483599ed53a60,0x9c92e809eb884a0],[75,3,71,2368,2364,2212,2360,2356,2224,2220,2216,2240,2340,2236,2344,2232,2348,2228,2352,65,53,45,41,33,25,17,13],[])]

set_option maxRecDepth 9999 in
private def dg4_19_1 : Ds := [
(0x1a2200a7d18050c12050853051054c18026b0360a0,[0x649cf324e399620,0x9452c819cd7cc60,0x830cd48e412c400,0x8c92c80ded74cc0,0x8990e1b17223520,0x799c94124364400,0x3458d4c9109b860,0x7198940e442c400,0x8b06f3490e9b520,0x6a4d060e412c400,0x619c9412432c400,0x89a0d48e6c59240,0x49a032862c24800,0x7b46a6062744800,0x7a65114d84185c0,0x1c23254d21311a0,0x7b9246444804a60,0x44466791ae62a60,0x930ad498f10ba60,0x60ccd4962144800],[75,3,71,2368,2364,2360,2356,2224,2212,2236,2220,2328,2232,2316,2240,25,13,2312,37,49,2332,2228,53],[0x2728c1ee6b16a4a0e62906208000201249]),
(0x629200a7d18050c12050853051054c18026b0360a0,[0x8116a3224314400,0x791c941a4314400,0x711e940e4614400,0x8116a3364314400,0x9104e82df14aa60,0x5a49070a2534800,0x591c811e2a34800,0x892507a56353a60,0x1808f8250151840,0x402968c462a980,0x711661162944800,0x7288f58a2744800,0x5915040e4614400,0x791431062944800,0x8910f5b87251a60,0x14a0a284875a660,0x400ef5a98473440,0x83c8a48a211c800,0x7ac8e50a2744800,0x9082579e0e4aa60,0x8388b48a2534800,0x300b0725a45b040,0x3450b1b5d023260,0x4446f3314e23660,0x90827815eb52660,0x909e43a92b70660,0x9082954ca481de0,0x9096554dc139200,0x88d0f3314923660],[75,3,71,2240,2236,2232,2228,2224,2220,2216,2212,33,25,17,13,61,37,49],[]),
(0xa4c22d81d18050c12050853051054c18026b0360a0,[0x83c8a48a411c400,0x7010f5918239940,0x481c5788c1610e0,0x8088b49a4554400,0x8104b4964654400,0x580ce6948744180,0x7846c522274c800,0x7846c536274c800,0x20de84ba4654400,0x105e74b24554400,0x7c9431051121e60,0x160d104c75a540,0x20e0652e284c800,0x105e74ba4554400,0x7904e51e284c800,0x680660c10562920,0x145240c1d279660,0x7888e522274c800,0x8046d49a4554400,0x4c4ae088cf64260,0x54a026848758e60,0x4c48f30c4c74260,0x5008f809011ad20,0x80c2d4964654400,0x7906a4864244400,0x54a0468c4858660,0x8a4b07182413260,0x9286d7a20709260,0x8046d4b24554400,0x4c4c32b08183a60,0x78c8a48a4144400,0x929e811c6b20660,0x928e1434437ae60,0x4c42c1146e7c260,0x4c4867ce0c189c0,0x5488812c677c260,0x2066791ae82920,0x7808e5212710d80,0x549e244c2b38c80],[75,3,71,2180,65,53,41,13,17,5,33],[])]

set_option maxRecDepth 9999 in
private def dg4_20_0 : Ds := [
(0xaa801561e013386ab3053331e0180c000c182080000a0,[0x5994919641a1000,0x625a740a819c800,0x20e0e5822ca1540,0x788c55a6818c800,0x134344263279d80,0x99c291d1aa644a0],[79,3,71,75,2480,2476,2180,2468,2444,2352,2460,2348,2336,1064,676,1304,680,1060,428,2340,176,780,2472,276,416,772,2496,912,2364,1416,560,2356,2232,808,17,932,408,2320,904],[]),
(0x92481a2200a7d18050c12050853051054c18026b0360a0,[0x8a90d24c70a3d60,0x9c8a170a0f6d0e0,0x8a1ee5118ba0e60,0x984503c94da3ca0,0x83c8950a211cc00,0x8cd6a7120f6d100,0x80449512432cc00,0x39672a35cc12c20],[79,3,71,75,2496,2436,2312,2364,2488,2484,2216,2332,2368,2228,2360,2452,2232,2224,1976,2220],[])]

set_option maxRecDepth 9999 in
private def Lg4_18 : List ℕ := [0x1ff01fe03fc0ff07f87f8ff3fdfe000000000,0x1800100fefe0007f03f83f87f1fcfefe0000000,0x1c0013f0001fc07f03f83f87f1fcfefe0000000,0x1e0011f0001fc07f03f83f87f1fcfefe0000000,0x10f01f00001fc07f03f83f87f1fcfefe0000000,0x11f01e00001fc07f03f83f87f1fcfefe0000000,0x13f01c00001fc07f03f83f87f1fcfefe0000000,0x100ff8000fe0007f03f83f87f1fcfefe0000000,0x1e001007e00fcfc07e001f83f0fc7e7efc00000,0x1f0010f801f0003f01f81f83f0fc7e7efc00000,0x1f801003e007c01f1f01f03e007c3e3e7df0000,0x40ffc00001fdf8003f83f87f1fcfefe0000000,0x100ffc00001fdf8003f83f87f1fcfefe0000000,0x607fe00000fcfc07e001f83f0fc7e7efc00000,0x1007fe00000fcfc07e001f83f0fc7e7efc00000,0x7f81f0001f0003f01f81f83f0fc7e7efc00000,0x10f81f0001f0003f01f81f83f0fc7e7efc00000,0x7f818780f00003f01f81f83f0fc7e7efc00000,0x80ffe0003e0007f03f83f87f1fcfefe0000000,0x100ffe0003e0007f03f83f87f1fcfefe0000000,0x307ff00000fc03f3e03e003f0fc7e7efc00000,0x1007ff00000fc03f3e03e003f0fc7e7efc00000,0x383ff800007c01f1f01f03e007c3e3e7df0000,0x1003ff800007c01f1f01f03e007c3e3e7df0000,0x80fff0001e0007f03f83f87f1fcfefe0000000,0x100fff0001e0007f03f83f87f1fcfefe0000000,0xc07ff8000f003c001f81f83f0fc7e7efc00000,0x1c3ffc00007c01f00f8f01e07803e3e7df0000,0x3ff03fe07fc1ff0ff8ff9ff7fc00000000000,0x7e017e00fc0000f0078078f03c1e01e3cf7800,0x701f701ee03c7003803800f03c1e01e3cf7800,0xff07e00fc03f003f83f87f03c1e1e0000000,0xaa01066608ccc3c41e0618c33319860c0001b0,0xa807019e0330cf047818630c30d860000f7800,0xa067061e0c303f01e0199b33000001e3cc6000,0x181f6618303c033019998330301801e3cc6000,0xf801f80000cc00f1860783c00cc661e3cc6000,0x1867181e3c30cf07e00000000cc661e3cc6000,0x286728660ccc30f1861f83c0000001e3cc6000,0x1e013386ab3053331e0180c000c1860c0001b0,0x7f0b60c2c0303606099a030f0181efc00000,0xa7d18050c12050853051054c18026b0360a0,0x2d81d18050c12050853051054c18026b0360a0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_17_0 : ∀ p ∈ mp dg4_17_0 ++ (mp dg4_17_1 ++ (mp dg4_17_2 ++ (mp dg4_17_3))), StV [(11, 2286572151)] 17 Lg4_18 p :=
  stV_append (batV_ok (by decide) dg4_17_0 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_1 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_2 (by decide +kernel))
    (batV_ok (by decide) dg4_17_3 (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_17 : (mp dg4_17_0 ++ (mp dg4_17_1 ++ (mp dg4_17_2 ++ (mp dg4_17_3)))) = Z4.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_19 : List ℕ := [0x3fc0201ff01fe03fc0ff07f87f8ff3fdfe000000000,0x7fe03ff03fe07fc1ff0ff8ff9ff7fc00000000000,0x156aa01066608ccc3c41e0618c3331986080001a0,0x30cc166660788cf00c31e18663cc0020160c0001b0,0x1a402aa01066608cc43c41e0618c33319860c0001b0,0x2a802aa01026608cc43c41e0618c33319860c0001b0,0x33c199861e0b3c030c786001c03b0d860000f7800,0x1a00ea807019e03304f047818630c30d860000f7800,0xc3c661807e0cf00033819d99b33000001e3cc6000,0x7c0001866181e3c30cf07e00004008cc661e3cc6000,0x303c1e1819e03f00c33e19c000000cc661e3cc6000,0x140cc0666061e3c303f07e0019c33800001e3cc6000,0x1561e013386ab3053331e0180c000c186080001a0,0x2b200a7d18050c12050853051054c18026b0360a0,0x1a2200a7d18050c12050853051054c18026b0360a0,0x629200a7d18050c12050853051054c18026b0360a0,0xa4c22d81d18050c12050853051054c18026b0360a0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_18_0 : ∀ p ∈ mp dg4_18_0 ++ (mp dg4_18_1), StV [(11, 2286572151)] 18 Lg4_19 p :=
  stV_append (batV_ok (by decide) dg4_18_0 (by decide +kernel))
    (batV_ok (by decide) dg4_18_1 (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_18 : (mp dg4_18_0 ++ (mp dg4_18_1)) = Lg4_18 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_20 : List ℕ := [0xaa801561e013386ab3053331e0180c000c182080000a0,0x92481a2200a7d18050c12050853051054c18026b0360a0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_19_0 : ∀ p ∈ mp dg4_19_0 ++ (mp dg4_19_1), StV [(11, 2286572151)] 19 Lg4_20 p :=
  stV_append (batV_ok (by decide) dg4_19_0 (by decide +kernel))
    (batV_ok (by decide) dg4_19_1 (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_19 : (mp dg4_19_0 ++ (mp dg4_19_1)) = Lg4_19 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_21 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_20_0 : ∀ p ∈ mp dg4_20_0, StV [(11, 2286572151)] 20 Lg4_21 p :=
  batV_ok (by decide) dg4_20_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_20 : (mp dg4_20_0) = Lg4_20 := by decide +kernel

section
variable (h0 : Cov 0 0 [(10, 2286572151)] 15 TB)
include h0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_16 : Cov 0 0 [(10, 2286572151)] 16 La_16 :=
  step (W := 1) (by decide) (by decide) h0 (ea_15 ▸ (st_append ga_15_0 ga_15_1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_17 : Cov 0 0 [(10, 2286572151)] 17 La_17 :=
  step (W := 1) (by decide) (by decide) (ca_16 h0) (ea_16 ▸ ga_16_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_18 : Cov 0 0 [(10, 2286572151)] 18 La_18 :=
  step (W := 1) (by decide) (by decide) (ca_17 h0) (ea_17 ▸ ga_17_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_19 : Cov 0 0 [(10, 2286572151)] 19 [] :=
  step (W := 1) (by decide) (by decide) (ca_18 h0) (ea_18 ▸ ga_18_0)

private theorem ca_20 : Cov 0 0 [(10, 2286572151)] 20 [] :=
  step (W := 1) (by decide) (by decide) (ca_19 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem q0 : CovV 0 [(11, 2286572151)] 21 (Z0.map Prod.snd) := startV isoT (ca_20 h0) y0

private theorem w0 : CovV 0 [(11, 2286572151)] 21 [] := q0 h0

private theorem q1 : CovV 0 [(11, 2286572151)] 20 (Z1.map Prod.snd) := startV isoT (ca_19 h0) y1

private theorem cg1_21 : CovV 1 [(11, 2286572151)] 21 [] :=
  stepV (by decide) (q1 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w1 : CovV 1 [(11, 2286572151)] 21 [] := (cg1_21 h0)

private theorem q2 : CovV 0 [(11, 2286572151)] 19 (Z2.map Prod.snd) := startV isoT (ca_18 h0) y2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg2_20 : CovV 1 [(11, 2286572151)] 20 [] :=
  stepV (by decide) (q2 h0) (eg2_19 ▸ gg2_19_0)

private theorem cg2_21 : CovV 2 [(11, 2286572151)] 21 [] :=
  stepV (by decide) (cg2_20 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w2 : CovV 2 [(11, 2286572151)] 21 [] := (cg2_21 h0)

private theorem q3 : CovV 0 [(11, 2286572151)] 18 (Z3.map Prod.snd) := startV isoT (ca_17 h0) y3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg3_19 : CovV 1 [(11, 2286572151)] 19 Lg3_19 :=
  stepV (by decide) (q3 h0) (eg3_18 ▸ gg3_18_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg3_20 : CovV 2 [(11, 2286572151)] 20 [] :=
  stepV (by decide) (cg3_19 h0) (eg3_19 ▸ gg3_19_0)

private theorem cg3_21 : CovV 3 [(11, 2286572151)] 21 [] :=
  stepV (by decide) (cg3_20 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w3 : CovV 3 [(11, 2286572151)] 21 [] := (cg3_21 h0)

private theorem q4 : CovV 0 [(11, 2286572151)] 17 (Z4.map Prod.snd) := startV isoT (ca_16 h0) y4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_18 : CovV 1 [(11, 2286572151)] 18 Lg4_18 :=
  stepV (by decide) (q4 h0) (eg4_17 ▸ gg4_17_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_19 : CovV 2 [(11, 2286572151)] 19 Lg4_19 :=
  stepV (by decide) (cg4_18 h0) (eg4_18 ▸ gg4_18_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_20 : CovV 3 [(11, 2286572151)] 20 Lg4_20 :=
  stepV (by decide) (cg4_19 h0) (eg4_19 ▸ gg4_19_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_21 : CovV 4 [(11, 2286572151)] 21 [] :=
  stepV (by decide) (cg4_20 h0) (eg4_20 ▸ gg4_20_0)

private theorem w4 : CovV 4 [(11, 2286572151)] 21 [] := (cg4_21 h0)

end

private theorem goal (hq : CovQ 2286572151 15 TB) (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (no : (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      (9444734656926049394710 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j))) :
    ∀ v, ∃ S : Finset (Fin 21), S.card = 5 ∧ ∀ w ∈ S, C.Adj v w := by
  classical
  have h0 := covQ.mp hq
  have ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False := fun x y z h1 h2 h3 =>
    hC {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  have cd : ∀ i j : Fin 11, i ≠ j → (9444734656926049394710 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = false →
      edgeBit 2286572151 i.val j.val = false := by decide +kernel
  have av : ¬ Fit (11, 2286572151) C := fun ⟨f, hf⟩ => no ⟨f, fun i j ne h => hf i j ne (cd i j ne h)⟩
  intro v
  let S : Finset (Fin 21) := Finset.univ.filter fun x => C.Adj v x
  have hS : ∀ x, x ∈ S ↔ C.Adj v x := fun x => by simp [S]
  by_cases big : 5 ≤ S.card
  · obtain ⟨U, hU, h5⟩ := Finset.exists_subset_card_eq big
    exact ⟨U, h5, fun w hw => (hS w).mp (hU hw)⟩
  · exfalso
    have cs : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases cs with h | h | h | h | h
    · exact noDeg (w0 h0) C ht av v S h hS
    · exact noDeg (w1 h0) C ht av v S h hS
    · exact noDeg (w2 h0) C ht av v S h hS
    · exact noDeg (w3 h0) C ht av v S h hS
    · exact noDeg (w4 h0) C ht av v S h hS

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H4 := goal

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H4 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H4.leaf
