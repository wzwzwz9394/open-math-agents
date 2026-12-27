import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H3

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


private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private theorem s0 : Cov 0 0 [(10, 2286572151)] 0 [0] := cov_base _ _ _

set_option maxRecDepth 9999 in
private def da_0_0 : Ds := [
(0,[],[],[0])]

set_option maxRecDepth 9999 in
private def da_1_0 : Ds := [
(0,[],[1],[0x8000000001])]

set_option maxRecDepth 9999 in
private def da_2_0 : Ds := [
(1,[],[1],[0x100800000001,0x110000000002,0x208000000003])]

set_option maxRecDepth 9999 in
private def da_3_0 : Ds := [
(6,[],[2,5,8199],[0x6208000000003,0x4308000200004,0x6208000200007])]

set_option maxRecDepth 9999 in
private def da_4_0 : Ds := [
(30,[],[10,2,13,12303,12295,5],[0x82020c00000003,0x106208000200005,0x8830800000000c,0x10620800040000f]),
(56,[],[8203,6,1,8195,9],[0x106208000000007,0xc8208000400008,0x10620800040000f])]

set_option maxRecDepth 9999 in
private def da_5_0 : Ds := [
(504,[],[14,2,6,12299,9,16403,17],[0x2906208000000007,0x2906100800200009,0x1948208000400018,0x290620800060001f]),
(348,[],[12307,12291,17,400,128,13,256,9,1],[0x940220c00200003,0x80a410c00200005,0x94830080020000c,0x90a018800200012,0x906228000200018,0x290620800060001f]),
(960,[],[8207,10,6,2,13],[0x290620800040000f,0x2146208000600010,0x290620800060001f])]

set_option maxRecDepth 9999 in
private def da_6_0 : Ds := [
(7672,[],[18,14,2,6,16407,21,9,16395],[0x31040629000000007,0x6188a101000200009,0x5188c40800020000b,0x52040311800200019,0x33148208000000038,0x6290620800040003f]),
(12760,[],[12311,2,12295,5,12299,21,16403,17,16399,13,9],[0x3118a40800060000c,0x23148308000800018,0x3214c208000600030,0x6290620800040003f]),
(16320,[],[12303,10,6,2,18,13,20503,21],[0x6290620800000000f,0x62904100c00800011,0x43146208000a00030,0x6290620800040003f]),
(31744,[],[8211,14,10,6,13,8195],[0x62906208000a0001f,0x53106208000400020,0x6290620800040003f])]

set_option maxRecDepth 9999 in
private def da_7_0 : Ds := [
(507840,[],[22,18,10,6,2,16399,13,20507,25],[0xe6290620800000000f,0xe41984101400200011,0xe52186208000400013,0xa620c4101c00200031,0x873146208000600070,0xe6290620800080007f]),
(1576734,[],[12315,10,2,16399,13,16391,5,25,16407,408,532,21,17],[0xa43986208000a00030,0x6611c2029000400043,0xe62906208000c00045,0x66388a40800040004c,0xe6290620800080007f]),
(2064384,[],[8215,18,14,10,6,2,21],[0xe62906208000e0003f,0xc72906208000800040,0xe6290620800080007f]),
(638720,[],[12303,10,12295,2,13,16411,5,20503,25,512,21,17],[0x473142020c01000030,0x4531c8308001000060,0xe6290620800080007f]),
(802240,[],[12315,12303,664,25,268,6,9,2,13,20499,21],[0x83298e208001000018,0x673148208001200030,0x873146208001000060,0xe6290620800080007f]),
(1047552,[],[12307,14,10,6,2,9,22,24603,25],[0xe6290620800060001f,0xe628c4101001200021,0xa73106208000e00060,0xe6290620800080007f])]

set_option maxRecDepth 9999 in
private def da_8_0 : Ds := [
(31965120,[],[26,22,18,10,6,2,20511,29,20495,13],[0x1062081073140000000f,0x20a419c4101800200011,0x204101cc520c00400013,0x1ca41a0c208000200017,0x20c520c4101c00400031,0x20e62906208000600033,0x1cc2080a41a000200071,0x110731462080000000f0,0x20e629062080008000ff]),
(201581048,[],[12319,16407,540,14,6,2,17,16395,9,29,20507,25,21,284],[0x18a83906208000a00060,0x20e62906100800c00089,0x19072906208000e00098,0x20e629062080008000ff]),
(140918720,[],[16415,2,16391,18,10,13,16399,5,29,20503,21,25,412,768,904],[0x20e62906208001000015,0x14883982018800600043,0x15033102011c00c00051,0x90720c2031400e00070,0x1504398620800060008c,0x14683104708000c00094,0x8e820cc508000e000b0,0x20e629062080008000ff]),
(66059264,[],[16403,14,10,6,2,26,22,17,24607,29],[0x20e6290620800000001f,0x20a438c4101801200021,0x20833882031400e00023,0x18e520c4102001200061,0x150731062080014000e0,0x20e629062080008000ff]),
(266338304,[],[8219,22,18,14,10,6,2,25],[0x20e6290620800160007f,0x1d062906208000800080,0x20e629062080008000ff]),
(108920862,[],[12311,18,16399,10,21,16391,2,13,5,20511,768,29,25],[0x907080c520c018000c0,0x20e629062080008000ff]),
(146280220,[],[16415,16387,412,512,29,13,780,656,25,21,9,276,1,152,17,5,648,900],[0x5072980220c00c00013,0x8640a00639401000015,0x864404e501801000025,0x5073148300800c0002c,0xd023142039001000031,0xd02298e408001000034,0x4a30204731000c00043,0x4042890638c00c00045,0x825181073100100004a,0x4a3400c411c00c0004c,0x4a2418e32000100008a,0x4c2410a019c00c00092,0x46521cc810000c000a8,0x48030d0538800c000b0,0x90619c20290010000c2,0x90638ca4080010000c8,0x20e629062080008000ff]),
(134184960,[],[12311,18,14,10,6,2,26,21,28703,29],[0x20e6290620800140003f,0x20e620c4101401a00041,0x190729062080016000c0,0x20e629062080008000ff]),
(118463488,[],[12307,14,12299,6,2,9,16415,17,24603,29,20503,25,21],[0xd073148208001c00060,0x15073106208001e000c0,0x20e629062080008000ff]),
(101694464,[],[12319,12307,796,400,29,10,13,6,2,25,24599,17],[0x14863a06208001c00030,0x11073146208001a00060,0x15073106208001c000c0,0x20e629062080008000ff])]

set_option maxRecDepth 9999 in
private def da_9_0 : Ds := [
(8387558400,[],[30,26,22,2,6,10,14,20499,17,24611,33],[0x4a0e6290620800000001f,0x498a440c4101c00200021,0x494834082039800400023,0x4148349cc208000400027,0x49cc520c4102000600061,0x4a0e62882020c00800063,0x3a0c520c41024002000e1,0x2a5073106208000a001e0,0x4a0e62906208000c001ff]),
(51556130296,[],[12323,18,14,20503,6,2,288,9,20511,21,672,776,33,29,25],[0x399282906208000e000c0,0x3a4c81040520c00400107,0x4a0e6188a101001000109,0x4a0e6188a40800120010b,0x4a0c72040311401200119,0x3a5062906208000400138,0x4a0e62906208000c001ff]),
(41003752952,[],[16419,16415,800,22,14,6,2,25,284,33,17,9,29,20499,1044,908],[0x4a0e62906100801400029,0x2a0c311d2101001200089,0x20d262a0e208000800098,0x2990748c4101001200121,0x22468398a208000800160,0x4a0e62906208000c001ff]),
(13722170112,[],[16407,18,16391,2,26,10,21,20511,5,29,13,20495,33,144,20515,640],[0x4a0e62906208001600033,0x4a0e6080a418801800045,0x4a0a4188e608001800054,0x12507080c520c01a0010c,0x4a0e6188a408001c00144,0x124c520d0708001a001c0,0x4a0e62906208000c001ff]),
(68451041280,[],[8223,26,22,18,14,10,6,2,29],[0x4a0e62906208001e000ff,0x424e62906208000c00100,0x4a0e62906208000c001ff]),
(27900510712,[],[12315,22,16395,6,2,25,20511,17,532,14,9,24611,33,29],[0x2a50419cc208002000180,0x4a0e62906208000c001ff]),
(37782544856,[],[16419,16415,2,16391,5,16407,33,29,540,17,276,13,25,21,9,392,160,780,156,1040,1024],[0x10cc5491070800180002c,0x4a0e6290620800220004c,0x125073148308002400058,0x1a4483948608001800064,0x49d03110c508002200068,0x80c54910718801c0008c,0x4a0e62906208002600091,0x1a507118a408002800098,0x41d2400cc508802600111,0x1a125218e208002800150,0x9808390a918801c00160,0x41c4448cc508002200190,0x4a0e62906208000c001ff]),
(60145033720,[],[16419,16411,22,14,544,25,6,2,9,288,33,916,29,17,1024],[0x3888940cc101402200029,0x1a5073148208002a00098,0x3248341ca2080024000a8,0x20d28398a208001a000e0,0x4a0e3118a101002800109,0x2a50419cc208002c00118,0x4a0e62906208000c001ff]),
(5778062976,[],[16419,16387,928,768,33,29,412,25,1,536,17,13,9,160,5,20503,16395],[0x81263a06511001800015,0x4a0e62906208002e00026,0x3a0a93102218002e00029,0xa4083986229001800043,0x804438ca941802600051,0x88e6190092a002200070,0xa500398a41880180008c,0x2a08930c0708802600094,0x9c8219928014022000b0,0xa126380a32080180010a,0x90033890532402600142,0x90e61892041402200160,0x29068324e200402600188,0x988219d09280022001a0,0x4a0e62906208000c001ff]),
(51572654016,[],[12323,16411,672,18,10,6,2,16399,21,13,33,24607,29,25,416],[0x3992829062080030000c0,0x4a0e62904100c02400111,0x3a5062906208002a00130,0x4a0e62906208000c001ff]),
(17045618688,[],[16407,18,14,10,6,2,30,26,21,33,28707],[0x4a0e62906208000a0003f,0x498a820c4101c03200041,0x494881882039802a00043,0x3a0c520c41024032000c1,0x3250729062080034001c0,0x4a0e62906208000c001ff]),
(34357641216,[],[12315,22,18,14,10,6,2,30,25,32803,33],[0x4a0e6290620800340007f,0x4a0e520c4101803600081,0x3a5062906208001e00180,0x4a0e62906208000c001ff]),
(8538316800,[],[12299,6,2,16411,22,9,16403,14,25,17,24611,24607,33,29],[0x1a5073148208003800180,0x4a0e62906208000c001ff]),
(25902940160,[],[12323,12311,928,532,14,17,10,6,2,21,33,28699,29],[0x315283906208003a00060,0x2a50731062080036000c0,0x31d092906208003a00180,0x4a0e62906208000c001ff]),
(30197383168,[],[12311,18,12303,10,6,2,13,16419,21,28703,33,24603,29,25],[0x21d093146208003a000c0,0x325072906208003c00180,0x4a0e62906208000c001ff]),
(32344604672,[],[12311,18,14,12299,6,2,21,20515,9,780,33,28703,29,25],[0x1a5073148208003c000c0,0x19d091040629003c00180,0x4a0e62906208000c001ff])]

set_option maxRecDepth 9999 in
private def da_10_0 : Ds := [
(0x1f1f3effc00,[0x2125008c438460],[34,30,26,22,24615,2,6,10,14,37,17,24595],[0x520c41029283980000001f,0xa398a448c4102000200021,0xa18820498a441c00400023,0x918820520e629000400027,0x9398a4520620800020002f,0xa3148838c4102400400061,0xa290694082039800600063,0xa2906941cc208000800067,0x941cc520c41028004000e1,0xa39841014834a0008000e3,0x940c4101cc5228002001e1,0x55250731062080000003e0]),
(0x1800fe07bfc0,[0x25073088128c00],[12327,20511,804,22,18,10,6,2,25,20495,13,420,24611,37,33,29],[0x83a9262906208000a00180,0xa4a0e41984101400c00211,0xa4a0e52186208000e00213,0xa4a0e620c4101401000231,0x8524e62906208001200270]),
(0x1c00771c1df8,[0x2125008c438460],[16423,20515,292,6,2,14,18,9,26,672,37,29,21,1048,33,20511,1152],[0xa4a0e6188a101001400049,0x54a0ea20cc208001000148,0x9428e629062080008001c0,0x9520e62906208000600207,0x9518202910311c00e00209,0xa4a0a4188e60800160020b,0x7328624148102400e00219,0x8524e62906208001800238]),
(0x130c01e7bfc0,[0x25073088128c00],[16423,16419,932,26,18,10,6,2,416,29,13,21,37,33,24599,1176,1040],[0xa4a0e62904100c01a00051,0x92a8833204101c01000111,0x9428e62906208001c00130,0x9514c820c4101c01000241,0x9520a43986208001c002c0]),
(0x781f3e39c00,[0xcc80804729120],[16403,14,20519,780,22,30,17,2,6,25,292,33,9,37,24611,1180,532],[0x850c474840521801600039,0xa4a0e62906208001e00078,0xa4a0e3118a101002000089,0xa4a0e628c41010022000a1,0xa4a0e520c4101802400281,0x5525073106208002600380]),
(0x3f3f7ff8000,[0x25073088128c00],[20503,18,14,10,6,2,26,30,34,21,28711,37],[0xa4a0e6290620800000003f,0xa398a920c4102002800041,0xa314891882041c01200043,0xa290691040839801800047,0xa41cc520c4102402a000c1,0xa290e6188204a001c000c3,0x849cc520c41028028001c1,0x6525072906208002c003c0]),
(0x1ff000000000,[0x20060a4e321440,0x480188e551900],[8227,30,26,22,18,14,10,6,2,33],[0xa4a0e62906208002e001ff]),
(0xc7f80001df8,[0x25073088128c00],[12319,26,20503,18,14,6,2,21,20491,9,24615,1060,668,37,33,29],[0xa4a0a4188e1018030000c9,0x8524e62906208003200300]),
(0x130c02760f1e,[0x25073088128c00],[16423,16419,10,20495,2,20487,13,5,37,33,20511,796,164,25,17,672,29,21,420,416,512,1160,1152],[0x62a8874a02018802000070,0x62a8e442462080020000b0,0x65152821c20188020000d0,0x65150939062080020000e0,0xa4a0e62906208003400105,0x5228e64a06208003000130,0xa424a43986208003400205,0x55112839862080030002c0,0x6524e82142018801400303,0x8524a41006709803400305,0x652507290620800140030c]),
(0x123c0276431e,[0x25073088128c00],[16419,16407,10,20495,2,20487,13,5,33,25,768,37,920,544,148,17,1168,29,21,796,1032,640],[0xa4a0e629020188036000a1,0xa4a0e629020188038000c1,0x53990951062080020000e0,0xa3148941c6208003600114,0x1020c951ca418801600123,0xa4a0e62906208003a00125,0x552504398620800160012c,0xa3148941c6208003800214,0x34a8c71202029002400250,0x338909518a4080024002c0,0x54a8873202018802000310]),
(0x2c98c038dd8,[0xcc80804729120],[16423,16419,16415,800,2,20487,33,37,25,29,17,412,21,13,5,9,20503,20499,256],[0x312886414e90800220002c,0xa4a0e62906208003c00031,0x4a0e6290620a803c00049,0x851523110c70800380008c,0x3509262a0e408002200098,0x8524a430c4708003800124,0x352448398a408002200160,0x34a88831ca208002200250,0x84a8e41984508003800290,0x849d461106508003800340]),
(0x33331e7b300,[0x2125008c438460],[20519,34,26,20511,2,18,10,20503,37,21,29,13,5,416,144,928,664,136,384,1176,912,1160,640],[0x25242020d0731401e0000f,0x6080a45212718801600017,0x20814941c8331401e00033,0xa18928080e629003e00045,0xa188e62912808003e00054,0x70812a310a810c03600055,0x6291481882049c01600071,0x2525073142020c01e000f0,0x6520a40806249c0160010d,0xa4a0623982029003e00111,0xa398624a0a408003e00114,0x74a8202a0c410c03600115,0xa398a4080624a003e00141,0x73112a080432a003600145,0x74a8c410c202a003600151,0x710cc44a8a808003600154,0x65206249ca4080016001d0,0x241d49080c520c01e0030c,0x6189482912708001600344,0x241cc520d4908001e003c0]),
(0x540f7940cc0,[0x2125008c438460],[16423,16411,676,152,2,5,37,13,1044,21,384,400,9,17,20511,276,20499,25],[0x312928398a408004000054,0xa4a0e62906208004200098,0x74a14629062080042000a4,0x2525073148308004400130,0xa4a0e62906208004600150,0x35250731444080048001c0,0x34292231c8508004000228,0xa320e92144308004600320,0x33a50a2988208004800380]),
(0x1f78f039c00,[0xcc80804729120],[16403,14,16395,6,2,30,22,9,20515,17,25,512,24603,37,140,24615,33],[0xa498a838403110048000a1,0xa4a0e629062080044000a8,0x3525073148208004a00260,0xa4a0e62906208004c002a0,0x5525073106208004e00380]),
(0x1500f671b300,[0x25073088128c00],[16423,16399,10,16391,2,13,5,20511,25,17,512,33,784,29,21,676,408,776,24611,1180,136],[0x9520e62902018804600051,0x9520a43986208004600054,0x2525073142020c04c00130,0x5229283986208005000150,0xa4a0e629062080052001a0,0x2524c541c8308004c001c0,0x54994741062080040002a0,0x4524c541c6208004800320,0x4525073142018804800380]),
(0xffff0000000,[0xcc80804729120],[12319,26,22,18,14,10,6,2,34,29,36903,37],[0xa4a0e629062080054000ff,0xa4a0c520c4101c05600101,0x8524e62906208002e00300]),
(0x3ff80e38000,[0xcc80804729120],[12311,18,14,16395,6,2,21,24611,908,26,29,37,28711,33,9],[0x3525071040629005800300]),
(0x4c8cc01e1d8,[0x24c00904828ce0],[16423,16419,16415,800,2,156,5,33,29,25,280,9,21,16407,37,17,20499,13,24591,160],[0x312928398a408005a0004c,0x2525073148308005c00058,0x3524483948608004600064,0x350887499050800520008c,0x151cc4020a918805a00098,0xa4a0e62906208005e00150,0x12140931d0a18804800160,0xa1a4483948608004200228,0x33a4c55208208004600290,0x1315472250018804800310]),
(0x118c01f83dc0,[0x20060a4e321440],[16423,16419,16411,672,6,2,9,16395,37,33,21,408,17,29,524,1152,1024,292,24607,288,1172],[0x321cca2a50208004400058,0xa4a0e62906208005c00098,0x35250731482080060000b0,0x450d28314e2080044000c8,0xa4248329cc208005c000d0,0x419cca2a50208004c00118,0x71206a3112101405e00121,0x452503398a208006200130,0x74088930d4101405e00221,0x44a8c53a062080062002a0,0x438d282994208004c002c0,0x940caa21cc208005c00320]),
(0x918cc03e198,[0x20060a4e321440],[16423,16419,16407,16395,5,37,20511,33,788,156,9,1,21,29,16,20499,160,20495,25,17,13,664],[0x1389035188901405e00058,0x148087519051880460008c,0x102487520c219404600091,0x1494680188750805e00098,0xa4a0e62906208006400111,0x1114e41a0c052404600150,0x51a406520871040640020c,0x1288e41990950004600248]),
(0x1308c26fbc00,[0x52441c60118a0],[16423,16403,804,400,10,13,2,17,16391,29,37,25,5,20515,160,33,904,24599,21,164,1152],[0x2198a441d4908004600034,0x93a0643154208005e000a4,0xa398882a42018805a000b0,0x25250731483080062000e0,0x1020e6524a418805000130,0x928d0621c2050805e00141,0x22a1263a82020c06200160,0x2394c820c2052404600241,0x149d0a30062290050002c0,0xa490c541c6208005a00340]),
(0x1c00f6183fc0,[0x2125008c438460],[16423,16415,26,1048,18,29,676,2,6,10,420,33,13,37,21,1152],[0x81954921c4101805c00051,0x4525073146208006600130,0x7514894186208006000150,0x5229283986208004a001c0,0xa4a0833984101406200211,0x6524a441c6208006800230]),
(0x138077ff8000,[0x52441c60118a0],[16407,18,14,16395,6,2,26,21,28703,9,37,29,20519,33,292,1036,1152],[0x9218a81894101c05a00049,0x54a0c720d4208006200148,0x35250731482080068001c0,0x5424c7104041a806200241,0x34a90710406290068002c0]),
(0x26158662680,[0x25073088128c00],[16423,16387,16419,928,33,668,29,21,384,9,17,16411,536,1,25,16395,37,13,5,128],[0x1381265206511004200015,0x101d264286520804200026,0x13a4085186229004200043,0x13a4682900251804200070,0x152500398a41880420008c,0x152126380a32080420010a,0x14a0a720d42300042001a0,0x14292601ca311004200209,0x1424a71914201804200290,0x14152419d4011804200340]),
(0xcff00003fc0,[0x25073088128c00],[12319,26,16399,10,6,2,29,20515,21,664,18,13,28711,37,33],[0x6524a441c6208006a00300]),
(0x1801fc0ffc00,[0x52441c60118a0],[12327,16415,804,22,16403,14,17,10,6,2,25,33,28707,37,29,548],[0x83a9262906208006c00180,0xa4a0e628c4101006000221,0x8524e62906208006600260]),
(0x7f7ffe00000,[0xcc80804729120],[16411,22,18,14,10,6,2,34,30,25,32807,37],[0xa4a0e62906208002c0007f,0xa3992520c4102006e00081,0xa315241882041c06600083,0x849cc520c4102806e00181,0x7525062906208005400380]),
(0xc07f7e00000,[0xcc80804729120],[12327,12315,1060,664,18,21,14,10,6,2,37,33,32799,25],[0x73292829062080070000c0,0x6525072906208005600180,0x7425462906208007000300]),
(0x3fcf6180000,[0x2125008c438460],[12303,10,6,2,16415,26,13,16407,18,29,21,28711,28707,37,33],[0x4525073146208007200300]),
(0x9f7fc000000,[0xcc80804729120],[12315,22,12307,14,10,6,2,17,28711,25,896,37,32803,33,29],[0x7525062906208007400180,0x5525073106208007000300]),
(0xf07f1e00000,[0xcc80804729120],[12315,22,18,12303,10,6,2,25,20519,13,32803,37,24607,33,29],[0x4425473146208007400180,0x7525062906208007600300])]

set_option maxRecDepth 9999 in
private def da_11_0 : Ds := [
(0x7e3f3f7ff8000,[0x14082282638c40],[38,34,30,26,18,14,10,6,2,24599,21,28715,41],[0x16a4a0e6290620800000003f,0x168398aa20c4102400200041,0x1673148a188204a000400043,0x1631040a4a0e629000600047,0x1473148b4a0620800040004f,0x1673152820c41028008000c1,0x166291491882041c00a000c3,0x168399492906208000c000c7,0x14941cc520c4102c008001c1,0x16a498a41882041c00e001c3,0x12a41cc520c4102c002003c1,0xcb5250729062080010007c0]),
(0x6000ff01e7bfc0,[0x14082282638c40],[12331,26,22,18,24607,10,6,2,424,1184,29,13,24611,41,37,33],[0x1285a8e62906208001200300,0x12b42862080e62900040040f,0x16a4a0a419c4101801400411,0x16a4a04101cc520c01600413,0x16a4a0a419cc208001800417,0x16a424c520c4101c01600431,0x16a4a0e62906208001a00433,0x16a424c2080a419c01800471,0x12b520e629062080004004f0]),
(0x700700f1e7bfc0,[0x14082282638c40],[16427,20519,808,22,18,30,2,6,10,25,420,13,33,1180,41,37,24611,1296],[0x16a4a0e41984101401c00091,0xea4256520c4101801800281,0x1075a9262906208000e00380,0x14b390662a04102401600411,0x16a49cc52206208001e00413,0x16a498a820c4101c02000431,0x10b3a9262906208000a00470]),
(0x780070771c1df8,[0x14082282638c40],[20523,20519,34,26,928,18,14,6,2,37,29,680,9,41,21,24587,1176,1292,1280],[0x16a29128188e101802200049,0xea29109189660800220004b,0x16a2912838c4101802400059,0x16a4a0a4080c311c02200109,0x16a4a0a4080c71880240010b,0xea424a43040312c02200119,0x16a4a0e6188a101002600149,0x12b3a883104062a0020001c1,0x12b20cea3150208002000348,0x16a4a0e629062080028003c0,0x4b081492906839800c00407,0x14b290203992312001a00409,0x16a398a41892808002a0040b,0x16a290e64040312402a00419,0x4b5242041cc520c00c00438]),
(0x60ec0c071c1df8,[0x14082282638c40],[16423,34,20491,6,2,26,18,14,9,24599,21,37,1152,24607,41,288,1304,29],[0x16a29128188e101802c00049,0x16a4a0e620ca208002e00148,0x1285a8e62906208002800307,0x12a290620810732c02a00309,0x16a3152820ce208003000448,0x10b3994929062080032004c0]),
(0x31ff000007bfc0,[0x14082282638c40],[12323,30,20495,10,6,2,22,18,25,24603,13,28715,1192,800,41,37,33],[0x16a498a41a04101c03400191,0x12b520e62906208003600600]),
(0x4c18027b03e1f8,[0x14082282638c40],[16427,16423,20511,548,14,6,2,17,9,20491,41,37,552,33,25,664,24603,1280,1152,292,24611,1292],[0x128594ca3906208002e000e0,0x16a4a0e62906208003800160,0x12b428e53106208002e001a0,0x169518a839062080038001c0,0x16a4a0e62906100803a00209,0xc55a0ea4906208003400260,0x169518a83906100803a00409,0xcb2a9283906208003400580,0x12b518a31110101c03a00609,0x16a4a0e62906208003c00618]),
(0x487800fe063fc0,[0x14082282638c40],[16423,20523,20511,676,18,10,2,21,13,156,37,420,41,5,25,424,768,33,29,1288,24611,928,1168],[0x16a4a0e61882029003e00141,0x16a4a0e61882029004000181,0x16a4a0e629062080042001c0,0x16a4a0e62906208004400214,0x16a4a0e62906208004600215,0x16a4a0e6290620800480021c,0x16a4a0e6188a408004a00234,0xa44a16a080e618802a00243,0x16a4a0e62902018804c00251,0xeb524c82906208004e00270,0x16a4a0e62906208005000414,0xeb329282906208005200580,0x10a598e9080622900220060c,0x12a590462a06708004400614,0x16a4a0e62906208005400630]),
(0x4718027b1381f8,[0x14082282638c40],[16423,16407,20523,808,14,6,2,20491,17,9,37,33,532,41,25,1052,292,916,1152,21,1304,652],[0x16a4a0e629062080056000a8,0x16a4a0e62906208005800188,0x1064a8e55906208002e001a0,0x14b4a0e5110c100c04c00229,0xc55a9283906208005a00238,0x124518a858c4101c03e00241,0x16a4a0e628c4101005c00441,0xcb525072906208005e00540,0xc82a9275906208003000580,0x1454a0e65906208003800640]),
(0x7000f70e07bfc0,[0x14082282638c40],[16427,20515,30,1180,424,10,6,2,22,18,13,25,33,41,28699,37,1280],[0x14941d641984101403c00091,0x16a4a0e52186208006000290,0x1495a0e62906208006200380,0x16a498a41a04101c06400411,0x16a49cc52206208004e00413,0x16a498a820c4101c06600431,0x12b520e62906208006800470]),
(0xe1c0135860f1e,[0x14082282638c40],[16427,16423,20515,548,10,2,164,5,37,41,24591,33,29,13,25,656,21,936,17,1052,20507,1048],[0x16a4a0e62906208006a00045,0xa459cc85246208002c00070,0x16a4a0e62906208006c00094,0xab4a0ea3106208005c00160,0xab229283986208002c001c0,0x12b518a441c6208004000230,0x12a5a0e43146208004000580,0x10b524e62906208002600603,0x12a59040304a819c04600605,0xab525043986208006e0060c]),
(0x5073043e06331e,[0x14082282638c40],[20523,20519,18,20503,10,2,1040,21,804,156,37,928,5,41,896,33,29,1304,13,424,25,144,1288,1160],[0x16a4a0e62906208007000015,0x4a4a0e62146b00407000055,0x128595473106208002600093,0x16a4a0e62906208007200095,0x12b3a8413146801007200115,0x12b428a70806231002600131,0x8951905080623ac04a00181,0x16a4a0e62906208007400183,0x4951903080853ac04400185,0x6b52502398a408004e0018c,0x8a4a0c53ac6208004a00190,0x16a4a0e62902018807600191,0x4a4a0c33ac8508004400194,0x16951d0608062290074001b0,0xeb519282906208002a00243,0x16a4a0e6188a408007800244,0x16a4a0e6080a418807a00245,0xca3ad28290620800740024c,0xe65a9282906208007c00283,0xeb328830810512404c00285,0x4752d090808331405a0028c,0x16951d06080a418807800444,0xc752568080622900740044c,0x16951d06188a408007a00454,0xea5a4c80806229002a00470,0x4a3a1693148308005a0050c,0x68115275a8c408004c00514,0xeb325480806229007c00530,0x107525662906208006e0060c,0x10b524c72902018802400640,0xe4329691890508004800644]),
(0x780073871c1df8,[0x14082282638c40],[20523,20519,296,6,2,14,18,26,30,33,676,9,41,37,21,1176,1280,20515],[0x12a3040b2910311c05400049,0xea494881896608006e0004b,0xe650c4b4148102404200059,0x16a4a0a4188e101806e000c9,0x6b525073148208006800238,0xea498ab20d0208006600248,0xea498ab4106208006400258,0xeb524c520d0208005a002c8,0x1495948341cc208000c003c0,0x14b4882041cc520c00c00407,0xe95082020d062ac06600409,0xea5882020d0931405a0040b,0xe950820410662ac06400419,0x6a588203148941c06800438]),
(0xb130c01e3bdc0,[0x25073088128c00],[16427,16423,16419,932,6,2,20491,37,41,29,33,21,544,25,17,9,13,24603,24599],[0x835a928398a208007e00058,0x16a4a0e62906100808000061,0x4a4a0e62906102c08000091,0x12b2a883320e208005800118,0x8b195274194208007e00130,0x12b514c820ce208005800248,0x8b28d0649d4208007e002c0,0x855a90931c6208007e004a0,0x12a59cc440ca208005800520,0x12a3ad03310a208005800680]),
(0x78030301e7bfc0,[0x14082282638c40],[16423,34,20523,928,26,18,37,680,10,6,2,29,21,20495,13,41,1176,1296],[0x16520d274184102807e00051,0x1255a8833204101c03800111,0x1673150a20c4102405a00341,0x16a4a0e629062080082003c0,0x14b314833a44102005e00411,0xcb2914941c6208008400430]),
(0xf0781f3e39c00,[0x14082282638c40],[20523,38,30,22,14,20499,6,2,1060,41,17,268,33,9,25,780,292,1308,532,1280,512],[0x14730c495840522007c00039,0xa41ad4941cc208008600078,0x10101d231296521807400089,0x12101d0312d462900740008b,0x1652292838c41018088000a1,0x1652292838c4608008a000a3,0xc1024e42a90312c078000a9,0x1262a90419d6208005a000e8,0x6941cc522d42080082001e0,0x10a58c474840521807400221,0x12b50c474040629007400223,0x16a49068398a208008c00228,0xc920c4852ce101404a00229,0x1662a0e41a92208008c00288,0xcb3a1431248101404a00289,0xca410a93840312c078002a1,0xea5a0c321522080056002a8,0x1275906a418a208005a003a0,0x1410256311cc522007c00681,0xa73250b5106208008600780]),
(0x1606c73860031e,[0x4a0428c710d20],[16427,16411,16407,1192,10,408,21,2,13,5,164,29,37,17,25,24611,41,33,20511,148],[0xa45a9283986208008e000b0,0x16a4a0e62906208009000150,0x16a4a0e62906208009200290,0xab525043986208009400380,0xab525072186208009600700]),
(0x1606c1f1e98c00,[0x14082282638c40],[16427,16403,1064,400,10,13,2,20487,41,25,33,20519,17,648,21,29,37,5,24607,20507],[0xa45a92839862080098000b0,0x16a4a0e62902018809a000c1,0x4a4a0e6290201ac09a00121,0x16a4a0e62906208009c00290,0x4b525073142020c09e00380,0xa65a5474106208009800540,0x16449d053286208009c00700]),
(0x5803c4f1f80cc0,[0x14082282638c40],[16427,16399,10,20507,1064,13,18,20503,21,2,5,37,20487,29,33,25,920,41,400,168,1312,776,1280],[0x14b4a0e4188c5080092000c4,0x14b4a0e43146208009c000d0,0xe65a928290620800a0002c0,0x16a4a0e6188202900a200301,0x4b525073142020c0a400380,0x16a4a0e6188202900a600501,0xeb52506188a408009400700]),
(0x1f03f3f0e38000,[0x25073088128c00],[16407,18,14,20511,26,34,21,28711,6,2,29,20491,9,37,41,664,908],[0x16a4a062290e101809400109,0x16a4a0e61040419409e00141,0x16a4a0c51040419c0a400501,0x6b52507104062900a800700]),
(0x6001fe03effc00,[0x14082282638c40],[12331,20515,936,26,22,2,6,10,14,29,20499,17,552,41,37,33],[0x1285a8e6290620800aa00300,0x16a4a0a438c410180ac00421,0x14b41c834882031406400423,0xea4a0c520c4102c06000461,0x12b520e6290620800ae004e0]),
(0x4c1801f3effc00,[0x14082282638c40],[16427,16423,1064,30,22,804,41,14,10,6,2,33,25,20499,17,37,1308,1172],[0x16a4a0e628c410100b0000a1,0x14b3948648c4102006000221,0x1495a0e6290620800b200260,0x1475992520c4102006000481,0x14b498a8390620800b200580]),
(0xfe7f7ffe00000,[0x14082282638c40],[20507,22,18,14,10,6,2,30,34,38,25,32811,41],[0x16a4a0e6290620800100007f,0x1683994520c410240b400081,0x16731544188204a00ae00083,0x166291431040941c06800087,0x16941cc520c410280b600181,0x1662a0e4188205240b200183,0x12a41cc520c4102c0b400381,0xeb52506290620800b800780]),
(0x3ffff000000000,[0x20c52082718160,0x14082282638c40],[12323,30,26,22,18,14,10,6,2,41003],[0x16a4a0e6290620800ba001ff]),
(0x1e073bc066001e,[0x14082282638c40],[16407,18,20523,20511,10,20495,21,2,13,5,168,41,25,29,33,24615,400,37,1060,640,20507,424,1288],[0xe42a5630810a11807a00035,0xe65a928290620800bc000f0,0x1073256a2902018808e001c0,0x1074994b2906208008e002c0,0xeb524c82902018809600340,0xeb4a9062906208009600380,0x16a4a0e6080a41880be00405,0x4b52507080c520c0c000700]),
(0x38ff8000001df8,[0x14082282638c40],[12323,30,26,20503,18,14,33,20491,6,9,17,2,28715,1152,41,37],[0x6b508204a0e62900c200600]),
(0x20b30c02760f1c,[0x14082282638c40],[16427,16423,20515,20511,160,41,37,5,796,13,416,33,29,25,20503,21,17,532,1,9,292,8,680,920],[0x205a8e6208a91a00be00105,0x16a4a0e6290620800c40010a,0x2b028e64a0a41880be00130,0x16a4a0e6290620800c600205,0x169520e6100650900c600430,0x16a4a0e6290620800c80060a,0xa5a4e81106129804600642,0xa5a507208a618404600688,0x27200a958d0a11807a006c0,0xcb524e82142018806a00702,0xcb525072906208006a00708]),
(0x1492cc0311c0de,[0x14082282638c40],[16427,16419,20519,288,2,168,41,5,33,13,520,25,9,20511,17,424,29,21,37,796,20503,808,548,160,404],[0x2052d04394c91880a6000a4,0x16a4a0e6290620800ca000c4,0x2b38109518a41880a6002c0,0x8b525053986208007600503,0x16a4a0e6290620800cc00509,0xc051489104eb1a00cc00511,0x6b3984a4a0a408004800518])]

set_option maxRecDepth 9999 in
private def da_11_1 : Ds := [
(0x1892cc0311c0de,[0x18243814928d00],[16427,16419,16407,20519,2,20487,41,21,13,548,17,9,5,37,20511,25,33,24603,29,20495,160,1024],[0x14b4a0e6290620800ca000a4,0x6222d27514c808009c000c4,0x6a4ac87120c508009c00250,0x2b38109518a41880a2002c0,0x4b1a0c951ca408007a00528,0x1093a8a2598830800ca00610]),
(0x24b23c0276431c,[0x14082282638c40],[20523,20483,424,768,1036,920,13,41,544,1168,668,1284,29,292,9,8,148,33,37,17,25,5,21,1],[0x853082b3a80940c07200045,0x2a5a4e81140321804c00053,0x429cca4a02b10c07000055,0x471902b3280941404600063,0x1308ab4248a38c07000065,0x86289611814849c072000a2,0x86289611814849c070000a3,0x404a8c140c853ac046000a5,0x8102126194e25a8070000aa,0x2b52507300a418804c000ac,0x8850163088a63a4072000c1,0x8850163088a63a4070000c3,0x140090e53212b1880cc000c5,0x8a4006b49447304072000e0,0x143424a23900132c0cc000e1,0xa341d444880132c0cc000e2,0x8a4006b49447304070000e4,0x2b3980a4a06229004c00113,0x400a069518eb21404600115,0x8608c0512d2752007200118,0x8130ca04256a3880700011a,0x628c8112d4849c0700011c,0x23014e24256a31004c00123,0x20391632894849804c00125,0x410212329cc45a80460012a,0x275994020d0512404c0012c,0x8559d461050302407200205,0x82199072a54b00407200214,0xa852c03390291180cc00215,0x71944922d0a0980700021c,0x14938c2b418052080cc00245,0x4a5a4e80146121804600251,0x82199072a54b00407000254,0x452505398430ac07000285,0x2a408ab49c8600c04c0028c,0x82395233200152c070002c1,0x4a400ab49c86184046002c4,0x8559d461050302407000305,0x4932c80504a819c0460030c,0x8a5a4a800cc111c07200310,0x8a5a4a800cc111c07000311,0x1482ac03488272180cc00314,0x14659524008e11a00cc00318,0x834054231d654800720040a,0x834054231d654800700041a,0x8b29cca4a02018807200422,0x1450182858ce91100cc0042a,0x2850965190e032404c00452,0xa224a8588c119c07000462,0x3119072a5445840700048a,0x14b4a0e62902010c0cc004a2,0x4b5250730ca4080046004a8,0x4520cc80a92059c046004c2,0x87114695810a098070004e0,0x8b525053986208007200508,0xaa0182858d272080cc0050a,0x4b3986a4a02029004600512,0x14b3148941c430800cc00518,0x8b29cca4a02018807000522,0x8b525053986208007000528,0x45405441996748004600618,0x2540d440196748804c00650,0x2828c8a12cc938004c00688,0x24281063a54b10c04c006c0,0xa42c444946730407000708,0x852c8208ca63a407000710]),
(0x622c98c038998,[0x14082282638c40],[16427,16423,16419,16415,800,33,37,28,1,29,9,256,41,20503,5,20499,25,136,392,21,17,13],[0x2202886414e91ac09a0002c,0x201288641cab1a409a00031,0x22501262a0e41ac09a00098,0x2b52408398a418809a00160,0x2b4a88831ca018809a00250,0x295a888314e218009a00448]),
(0x2a0f0a0061b31e,[0x14082282638c40],[16427,16419,936,160,2,10,5,412,33,13,41,29,512,21,25,17,20519,20507,37,640],[0x2032d2a3a0a418808a00150,0xca595074906208009000260,0x16a315074906208009000290,0x2b3014941ca418808a004a0]),
(0x66f0ac0678300,[0x14082282638c40],[16407,16399,10,16391,2,13,5,20523,21,1064,17,33,904,25,41,29,512,20519,24603],[0x4b525073142020c0ce00150,0x16a4a0e6290620800d000260,0x12a5a0e6290620800d000290,0x4952ca7320830800ce004c0,0x16a4a0e6290620800d200540,0xab52507218620800d400700]),
(0x130540f4940cc0,[0x4a0428c710d20],[16427,16423,16415,680,2,156,5,41,9,21,20515,256,13,17,392,33,16411,37,29,25],[0x6b12928398a40800d000054,0x625a909398850800d000098,0x4b52507314830800d600130,0x694296231c850800d000228,0x694188551d620800d000380,0x684a84b31ca40800d000424,0x68498a451c4b0800d000540]),
(0x1501f78a039c00,[0x14082282638c40],[16427,16415,808,284,6,2,9,41,17,24615,25,512,532,21,13,20515,408,24599,29],[0x834a965399020800ce000a8,0x16a4a0e6290620800d600130,0x10a4ace6290620800d600148,0x6b52507314820800d800260,0x16a4a0e6290620800da002a0,0x8b5250730ca20800dc00380,0x8b4a8672a0c20800ce00450,0x1674a14530c820800da00640,0x8852566394620800dc00700]),
(0x2a0540f7940cc0,[0x4a0428c710d20],[16427,16423,16399,16395,2,5,16391,37,13,776,21,9,676,1308,17,920,384,41,24611,33,29,25,400],[0x6b12928398a40800d200054,0x4b52507314830800da00130,0x625a928398a40800de00150,0x6b52507314440800e0001c0,0x16a4a0e6290620800e200320,0x6b52507314820800e400380]),
(0x1601f7c9818c00,[0x14082282638c40],[16427,16403,1192,144,2,5,384,10,13,41,37,24611,25,21,784,17,404,20511,668],[0x625a928398a40800d4000b0,0x1253110752c620800d000150,0x4b52507314830800dc00260,0x16a4a0e6290620800e0002a0,0x4b525073142020c0e600380,0x1674a145310620800e400640,0xab52507310620800e800700]),
(0x7ef0f01e78000,[0x25073088128c00],[16407,18,16399,10,6,2,34,26,13,20519,29,21,640,28703,41,37,400],[0x16a3992820c410140e600141,0x16a4a0e6290620800d800150,0x8b52507314620800ea004c0,0x16a4a0e6290620800ec00540,0xcb52507290620800ee00700]),
(0x5401f78b039c00,[0x14082282638c40],[16427,16403,14,16395,6,2,9,17,20515,21,652,29,37,916,25,808,512,284,896,1312],[0x14b498a8384031100e0000a1,0x14b4a0e6290620800da000a8,0x6b52507314820800ec00260,0xc55a928390620800f0002a0,0x16a4a0e6290620800f200340,0xab52507310620800f400380,0xca3ad09290620800ce00540,0xab51cc9410620800e600640,0xab52507310620800dc00700]),
(0x7ef8f80e38000,[0x25073088128c00],[16407,18,14,16395,6,2,34,21,24615,26,9,37,268,24607,41,29,640],[0x16a39928104041940dc00141,0x16a4a0e620ca20800dc00148,0x6b52507314820800ee004c0,0x16a4a0e6290620800f400540,0x6b41d49104062900ee00700]),
(0x7ec3b319e0000,[0x14082282638c40],[16407,18,16399,10,16391,2,21,37,20519,5,25,768,41,33,13,28715,29,24611,676,416,912,136],[0x16a4a0e6188202900de00141,0x16a39928188a40800de00144,0x89315075a8620800e000490,0x4b525073142020c0f0004c0,0x4b52507080c520c0f600540,0x8941cc55a8201880e000610,0x16a4a0e6290620800f800680,0x4b41d49314830800f000700]),
(0x341500f271b300,[0x14082282638c40],[16427,16423,16399,10,2,16391,13,5,20511,29,21,552,17,25,33,28707,41,20507,37,640,136],[0x4b525073142020c0f200130,0xab22928398620800f800150,0xa45a90931c620800f8001a0,0x4b524c541c830800f2001c0,0xab49947410620800d2002a0,0xa9598ea220620800d200450,0x169298ea220620800d000700]),
(0x1feffff0000000,[0x14082282638c40],[16415,26,22,18,14,10,6,2,38,34,29,41,36907],[0x16a4a0e6290620800b8000ff,0x1683a8c520c410240fa00101,0x169428a4188203980fc00103,0x12a41cc520c4102c0fa00301,0x10b524e6290620800ba00700]),
(0x300ff7f0000000,[0x10c23946b50020,0x14082282638c40,0x4c3114803a960],[12331,12319,1192,796,22,18,25,14,10,6,2,36899],[]),
(0xff8f70e000000,[0xc0b218e540440,0x25073088128c00],[12303,10,6,2,16411,22,18,13,28711,1024,30,33,41],[]),
(0x461800fc09bf00,[0x14082282638c40],[16427,16423,1064,420,10,13,2,16391,37,29,33,17,16415,5,41,20507,25,28695,21,512,168,412],[0x4b525073142020c0fe00130,0x485256531c830800fe00160,0xab22927320620800de00190,0x623a169518a40800f800230,0x2b4980851c622900f800260,0xa92296831c201880de00540,0x27028cb4a0622900e800580]),
(0x13118c00f83dc0,[0x14082282638c40],[16427,16423,16419,932,6,2,288,9,37,29,808,13,28691,25,41,33,24599,17,292,16399],[0x834292b298e20800fe00098,0x6b5250731482080100000b0,0x8b50d28314e20800da000c8,0x8b19cca2a5020800f200118,0x8b41ca3499420800fe00130,0x16a4a0e629062080102002a0,0x8530d47425620800e6002c0,0x16450d28314e20800d600450,0x8851ccb494620800da00520,0x8732d05524620800e600620]),
(0x2a04c8cc01e1d8,[0x14082282638c40],[16427,16423,16415,16407,2,5,16391,29,9,788,280,37,160,21,13,20515,41,1300,24595,24591,33,25,17],[0x250248a5a0c71880de0004c,0x4b525073148308010200058,0x6b52448394860800e200064,0x255a4e8028c41880de00098,0x625a928398a408010400150,0x2b2140931d0a1880e000160,0x6b3a4c5520820800e200290,0x2b31547225001880e000310]),
(0x461801fc0fbc00,[0x14082282638c40],[16427,16423,16415,804,2,6,10,16399,13,41,37,25,540,21,33,656,1280,29,424,28707,420,1304],[0x8541d66524620800d8000b0,0x16a4a0e62906208010000130,0x8b525073146208010600160,0xab22927320620800d800190,0x1695148641c62080100001a0,0xa441d66524620800ec00230,0x103491672a84101810200241,0xab524883986208010800260,0x1091954722c4101810200441,0xaa59cc84906208010800540,0xa8229263ac620800ec00580,0x1492196541c6208010000640]),
(0x4c118277ef8000,[0x14082282638c40],[16427,16407,936,532,14,17,6,2,16395,21,33,41,29,9,20519,292,37,1036,28699,25,296,1280],[0x64398a942d420800da00068,0x148490a732c6208010200148,0x16839526510620800fe00160,0x6b5250731482080108001c0,0x834a0eb518a20800f000260,0x1672a9064840311010400281,0xab525073106208010a002c0,0x893a1462840312c0de00481,0x8a42567198a20800f600580,0x10a394c9590620800fe00680]),
(0x222918cc03e198,[0x14082282638c40],[16427,16423,16407,16395,5,20483,41,808,37,33,20515,29,25,13,392,21,17,1,9,128,20511,512],[0x221a4c55208b01c0e200058,0x2a018a75a1231100e200091,0x2259ca6020835240e200098,0x20514c91a0eb1100e200111,0x2b114e41a0c05240e200150]),
(0x7001f60c0ffc00,[0x14082282638c40],[16427,16419,30,1180,552,14,10,6,2,22,33,37,9,41,32795,25,1280],[0x12432d4540c4101c100000a1,0xab51cc9410620800fc00260,0x10b3154939062080106002a0,0xc55a928390620800ea00380,0x16a4948838c4101810800421,0xeb518a94106208010c00460]),
(0x4e00f7ffe00000,[0x14082282638c40],[16411,22,18,16399,10,6,2,30,13,32803,33,25,41,20523,37,424,1168,1280],[0x147299241a04102c0fe00091,0xca49d0522c6208010800290,0x8b525073146208010c00380,0x16a4a0e520c4101810a00481,0xeb525062906208010e00580]),
(0xfff00f1e00000,[0x14c408ce042c40,0x14082282638c40],[12315,22,18,16399,10,6,2,25,24615,1040,32811,33,24607,41],[]),
(0x33fe00000ffc00,[0x25073088128c00],[12323,30,16403,14,10,6,2,33,20519,25,796,22,17,41,37],[0xeb518a94106208011000600]),
(0x6003fc07ff8000,[0x14082282638c40],[12331,16419,936,26,16407,18,21,14,10,6,2,29,41,37,33,680],[0x1285a8e62906208011200300,0x16a4a0e620c4101410600441,0xeb51928290620800fc004c0]),
(0x27effc00000000,[0x14871802232160,0x14082282638c40],[12319,26,12311,18,14,10,6,2,21,32811,1024,33],[]),
(0xff9f60c000000,[0x14082282638c40,0x10623150038560],[12307,14,10,6,2,16419,30,17,16411,22,33,25,32811,37],[])]

set_option maxRecDepth 9999 in
private def da_11_2 : Ds := [
(0x23effe00000000,[0x486188072a160,0x14082282638c40],[12319,26,22,12307,14,10,6,2,29,28715,36903,20515],[]),
(0x3e0ff0f0000000,[0xc222180551d60,0x14082282638c40],[12319,26,22,18,12303,10,6,2,29,24619,1040,33],[])]

set_option maxRecDepth 9999 in
private def da_12_0 : Ds := [
(0x1f87e3f3f7ff8000,[0xd223856a41400],[42,38,34,30,26,28719,2,6,10,14,18,45,28695,21],[0x18a41882062d4941c0000003f,0x3128398ab20c4102800200041,0x30831040b41cc552400400043,0x30831040b5250731400600047,0x2c831040c525073140040004f,0x2d28398ac510620800020005f,0x31073154920c4102c004000c1,0x30e62916a188204a0008000c3,0x30620816a4a0e629000a000c7,0x30e62916a4a06208000c000cf,0x314941cc520c4102c006001c1,0x3128398a4188205a800a001c3,0x316a4a0e62906208000e001c7,0x2d4941cc520c41030004003c1,0x312818820398a45a800c003c3,0x2d44188204a0e62b0002007c1,0x198b525072906208000000fc0]),
(0x30003fe01f3effc00,[0xd223856a41400],[12335,24615,1068,30,26,22,14,10,6,2,556,17,33,1316,45,41,37],[0x292c5a0e62906208001000600,0x316a498a440c4101c01200821,0x316a494834082039801400823,0x316a4948341cc208001600827,0x316a49cc520c4102001800861,0x316a4a0e62882020c01a00863,0x316a4a0c520c4101c01c008e1,0x298b4a0e62906208001e009e0]),
(0x38001ef0f01e7bfc0,[0xd223856a41400],[16431,24619,428,10,6,2,18,22,26,13,34,936,29,1312,37,45,41,24615,1408],[0x316a4a0a419c4101802000111,0x1d6a4b0c52206208001c00510,0x2d4c4a0e62906208000c00700,0x2d8a4a0e6290620800080080f,0x2d88398a41a84102401400811,0x316a41c41024c520c02200813,0x316a398a41a50208002400817,0x316a41cc520c4102402600831,0x316a4a0e62906208002800833,0x250c3994520c4102c01600871,0x298b4a0e62906208002a008f0]),
(0x2387000f0f1e7bfc0,[0xd223856a41400],[20527,20523,1196,34,30,22,18,10,6,2,37,424,45,25,13,41,1436,1296,24603],[0x316a315241a04101c02c00091,0x316a399252206208002e00093,0x316a3152820c4101c030000b1,0x2cec490662a04102803000191,0x2d0c10407324a41a801600411,0x256a104083b08331402600413,0x2d2c10408398a41a802400431,0x2d4c3148941c6208000a00470,0x2d8839922080a41a801600881,0x254b41d820808331402600883,0x2d8941cc2080a41a802400981,0x2d8a4a0e62906208000a00b80]),
(0x3801c01f1f3effc00,[0xd223856a41400],[16431,20523,940,26,22,34,14,10,6,2,29,552,17,37,1312,45,41,28711,1428],[0x316a4a0a438c4101803200121,0x2cec428c520c4102401c00501,0x2d4c4a0e62906208003400700,0x2d88290e650c4102401800821,0x2d8920cc55082041c02600823,0x316a3992520c4102003600861,0x2d8a4a0e629062080038008e0]),
(0x3c001e0f70e07bfc0,[0xd223856a41400],[20527,20515,30,1308,38,22,18,33,10,6,2,428,41,25,45,13,28699,1060,1424,1408],[0x31662a9241a04101c03a00091,0x2d8102503128e629002e00093,0x31662a92820c4101c03c000b1,0x316a498a41a04101c03e00211,0x316a49cc52206208004000213,0x1d69518a820c4103003e00231,0x316a4a0e41984101404200291,0x256a61cc520c4102002400381,0x2985221673246208003600690,0x316a4a0e62906208004400780,0x2d86290683a84102401a00811,0x2d8520407328624a002800813,0x3168398aa20c4102404600831,0x258b520e62906208004800870]),
(0x303870383f7ff8000,[0xd223856a41400],[20523,38,20491,6,2,30,26,18,14,9,24599,41,292,21,28707,45,33,1280,1420],[0x31673148a1892102004a00049,0x31673148a1892808004c0004b,0x29673148c48c4102004c00059,0x3167328a41892102004e000c9,0x316a498a820ce208005000248,0x316a49488188e101805200249,0x316a498a83906208005400258,0x1d69520c520d82080050002c8,0x316a4a0e62906208005600607,0x25683906a104062b004600641,0x218732d492906208000e00838,0x3168398aa20d2208005800848,0x3168398aa4906208005a00858,0x31683a8c520d2208005c008c8,0xd8b525073148208005e009c0]),
(0xf831f8f00007bfc0,[0xd223856a41400],[16419,30,24623,796,22,18,38,33,10,6,2,25,24591,13,41,1444,45,28715,1040],[0x3168398a41a84102406000191,0x29873040522d2818802800193,0x3168398aa20c41024062001b1,0x20ea4b16629062080044001f0,0x316a498a41a04101c06400211,0x316a4a0e520c4101806600281,0x316a49cc520c4102006800a01,0x258b520e62906208006a00e00]),
(0x3f8fe7f7ffe00000,[0xd223856a41400],[24603,22,18,14,10,6,2,42,38,34,30,25,32815,45],[0x316a4a0e6290620800000007f,0x31283996520c4102806c00081,0x3107315641882052401e00083,0x30e6291631040a4a002a00087,0x2ce62918a4a06208002a0008f,0x31073292520c4102c06e00181,0x30e62a504188205a803800183,0x30c522d431040941c04800187,0x2d4941cc520c4103006e00381,0x3128398a4188205a803400383,0x296941cc520c4103006c00781,0x1d8b525062906208007000f80]),
(0x187fe000001e7bfc0,[0xcab4904839820],[12327,34,24607,26,22,18,10,6,2,416,13,28719,29,1448,24591,45,41,37],[0x316a398a41a44102007200311,0x316a41c41024c520c07400313,0x314b41cc520c4102407400331,0x298b4a0e62906208007600c00]),
(0x26060047b80fc1df8,[0xd223856a41400],[16431,16427,24615,296,6,2,18,14,9,21,24599,45,300,41,920,680,24603,37,33,1420,1408,1024],[0x20ec3256a1040520c066001c0,0x20ec4994b29062080066002c0,0x21875a8c91040520c06600340,0x218752d262906208006600380,0x316a4a0e6188a101007800409,0x1ccc4a16a29062080072004c0,0x314b39928188a101007800809,0x1d865a9282906208007200b00,0x218b4a8c71040520c02000c07,0x298b398a41892102007800c09,0x316a4a0e6188a408007a00c0b,0x316a424c72040311407a00c19,0x218b524e62906208002000c38]),
(0x24c6007887c039df8,[0xd223856a41400],[16427,20527,20511,812,22,14,6,2,296,9,25,1068,41,1060,45,17,29,24595,33,1280,1428,908,24615],[0x316a4a0e4198a208007c00288,0x316a4a0e4198a208007e00308,0x316a4a0e62906208008000380,0x316a4a0e628c4101008200421,0x316a4a0e628c4408008400423,0x316a4a0e62906100808600429,0x316a4a0e520c4101808800461,0x316a4a0e3118a101008a00489,0x18ac4a9641a0e208006000498,0x2d8a4a0a43040311c07a00821,0x21875a9262906208007400b00,0x296c214e640c4102408200c21,0x256c3a144198a208003a00c60]),
(0x243e0047b881c1df8,[0xd223856a41400],[16427,16415,24623,812,1180,18,14,6,2,21,680,1060,9,45,33,41,24587,37,896,29,1432,1292],[0x28ec49566104041a007c00281,0x316a4a0e61040419408c00301,0x1d2852d862906208006600380,0x28ab31d8920d0208007c00448,0x1cc94316a1040520c02400487,0x28ec215660812312008a00489,0x316a4a0e6188a408008e0048b,0x2187598a448c4102808e00499,0x1d8b5192829062080024004b8,0x310732d4920ca208008c00848,0x1d6c424ca1040520c06800940,0x1d2652d882906208006800b00,0x1d6c3250a1040520c06600c40]),
(0x219e000ff01e7b300,[0xc41480e451900],[16427,20503,18,20487,2,26,10,936,21,24611,5,29,13,45,424,1184,640,37,33,41,144,1060,1304,1288],[0x316a4a0a41882039809000301,0x316a42420398a418809000310,0x250c5a8e62906208009200433,0x316a4a0e6188a408009400444,0x316a4a0e6080a418809600445,0x316a4a0e6290620800980044c,0x316a424a4188e608009600454,0x316a42462080e6290098004c4,0x316a4a0e6188a408009a00844,0x25885a8e62906208009c00b00,0x216c4a862080a439804a00c0c,0x296c310e9188a808009400c44,0x216c524a43986208004a00cc0]),
(0x7070058270e3e1f8,[0xd223856a41400],[16431,16427,20519,808,664,14,556,45,37,21,6,2,17,29,24587,9,41,25,33,24611,24607,680,1180],[0x316a4a0e62906100809e00089,0x18ac3a12a59062080064000e0,0x316a4a0e628c410100a000141,0x2987599054906208008c002a0,0x19855a9283906208006400380,0x298b398a84906208007e00460,0x296c4a0a63906208007e00b00,0x298b390651190102408600c09,0x1d8b429262906208004200c18]),
(0x281d81300c1e7bfc0,[0xd223856a41400],[20527,20523,20519,26,932,18,10,2,424,29,37,41,160,1024,33,5,1296,1176,45,1416,21,13,24599,20515,684],[0x316a4a0e6290620800a200055,0x316a4a0e6188202900a400141,0x316a4a0e6290620800a600143,0x1d4c12065218204ac08600151,0x1d4c320a4188204ac088001c1,0x314b424a4080623980a400241,0x1d8a4192b0806229008800243,0x96a41d2c080a619008600245,0x314b42420188a43980a6002c1,0x250b530a43982018802e00303,0x28e562c890806232008400341,0x256862862080e629002e003c0,0x31285a820290e61880a400414,0x1c48530204ac6521808600415,0x1cc8530204aca41880880041c,0x31285a862080e62900a600434,0x40a5b0624a0a439802800503,0x1ca8530624ac2021808e00511,0x56c028a4398624a002800530,0x310952c62398a40800a400814,0x310952ca4398201880a60081c,0x1d06628622912b08008800834,0x1d02628861952b08008600854,0x58b50128188e629002800a0c,0x1d8a4152b1888608008e00a44,0x54062ce62912818802800ac0,0x258a5a0e62906208002e00c0c,0x296c29c20224c818808400c14,0x254c42c20188a439802e00c30]),
(0x24c4c11887c039df8,[0xd223856a41400],[20527,20523,20519,22,804,14,6,2,296,25,37,17,540,41,908,45,9,1172,29,1440,932,24611,33,1068,1408,1280],[0x316a4a0e6290610080a800029,0x316a4a0e6290620800aa0002b,0x316a4a0e6290610080ac000a9,0x20ec2a96931062080042000b8,0x96a4a0e530c810300a800129,0x29875904830ca10240ac00229,0x21875a8a41a4c208004200268,0x316a4a0e4198a20800ae00288,0x1d4c291010256311808400289,0x316a4a0e6290620800b000298,0x314b3a126290620800ae002a0,0x1d8a410a958403118084002a1,0x316a4a0e6290620800b2002a8,0x314b3a124198a20800b0002e0,0x28ec291610190312408e00489,0x18ac4a9641a0e208006200498,0x316a4a0e520c410180b400501,0x25885a8c3104072900a600503,0x316a4a0e3118a10100b600509,0x198b2a9283906208004600518,0x314b3a123114810180b400901,0x250c3296100c472900a600903,0x314b3a12628c410100b600921,0x196c4a8a41a0e208004600960,0x2987590a64040312408e00a21,0x19855a9283906208006200a60,0x258b520e62906208003c00d00,0x298b3a0c31148102408800d01]),
(0xe06608c0c07e0cde,[0xd223856a41400],[16431,20523,20519,936,172,2,18,21,10,37,684,45,796,5,41,13,29,33,1040,25,928,24591],[0x316a4a0e6080a41880b800105,0x1ccc5a928290620800ba001c0,0x316a4a0e6188a40800bc00244,0x298b39928188a4080090004c0,0x2d4c21927100612a00a200815,0x58b524083986229004000a03,0x2d4c19526080474100aa00a05,0x2d4c1952611c204100ac00a11,0x2d4c41927080622900a600a30,0x198b524e80806229005200c03,0x298b188c4080e92a009600c05,0x58b40149398a418804c00c0c]),
(0xa66608c808780cde,[0xcab4904839820],[16419,20527,1324,672,18,10,2,13,168,21,5,33,400,25,41,37,45,160,776,1168,1424,1288],[0x316a4a0e6290620800be00115,0x1d4c194460812b2200aa00145,0x1ccc5a928290620800c00014c,0x316a4a0e6290620800c200183,0x212659d8a290620800c2002c0,0x1d8a314434ac202200aa00311,0x1d864292b188a40800c000330,0x1d8b51928290620800c400c80]),
(0xb878013035860f1e,[0xd223856a41400],[20527,20523,20519,10,2,552,1040,37,25,928,680,33,29,788,17,21,45,41,5,24591,13,1176,1444,544,1436,664,152,1196,940,416,1416,1288,1032,1408,1280,768],[0x316a4a0e6290620800c600045,0x2d8a29128100e30980be00065,0x8ea4aca6620201900ac00071,0x96a4a0e62906c0040c600095,0x316a39928214201880c600105,0x2d8a4a0a40082638c0be00115,0x8ea2992b430640800ac00134,0x316a4a0e6290620800c800145,0x148c5a928398620800ca00170,0x2d4c020444942638c0be00185,0x316a4a0e6290620800cc00194,0x256c22905398201880b6001d0,0x96a39928214011b00c600225,0x2d4c110082a4e30980be00245,0x316a39928214201880cc00261,0x94762d06494201900ac002c1,0x258b314ea410620800b600360,0x9474198b2a4640800ac00384,0x15843a8c85a4620800ca003c0,0x58b019493a06229005200413,0x316a4a0e6290620800ce00415,0x316a39928214201880ce00425,0x58b5240641ca41880520042c,0x316a4a0e6290620800d000430,0x316a4a0e6290201880d200431,0x316a39928214620800d200434,0x56c399090286229005200883,0x314b2a08649c620800ce00885,0x314b218a83a4201880ce00a05,0x56c424e6500a418805200a0c,0x314b2a08649c620800d000a80,0x314b2a08649c201880d200a81,0x314b218a83a4620800d200a84,0x158b51128398620800d400c03,0x316a4a0e6290620800d600c05,0x158b4a14431c201880d400c0c]),
(0x1e0780070771c1df8,[0xd223856a41400],[20527,42,34,24615,26,928,18,14,6,2,9,45,680,37,29,21,296,1176,1420,1408],[0x30e62916a189210200d800049,0x24e62914b189880800d80004b,0x30e61890a4948102c0c000059,0x30e65a8a4081031240d800109,0x30e642862081692900c00010b,0x24e652ca4404031300d800119,0x30a43a8c8189610240ca00149,0x24c55b107104041a8062001c1,0x24c541d6c20d4208006200348,0x20e662d49290620800da003c0,0x256c20cea315020800b000448,0x298b081061892521c0a600449,0x298b20ce9418a20800b000458,0x256c3a883104062a00b000501,0x298b3a483104083140b000503,0x298b41820290e31240a600509,0x316a4a0e6290620800dc00540,0x256c3a8a6104041a00ae00541,0x256c298ea20d020800ae00548,0x154920d8b1040839805600c07,0x3128290203996312809200c09,0x2c20399282918a18809200c0b,0x2c204a0e650c4523009200c19,0x154962c8341cc208005600c38]),
(0x3019e130cc061b31e,[0xd223856a41400],[20527,20519,1068,26,932,18,10,2,21,664,29,1312,912,37,45,1152,5,41,24591,13,144,1176,33,1416,1288],[0x316a4a020398a41880de00015,0x2d8a10528398650100ce00055,0x116a3a12c188202980b600071,0x116a4a02031cac10c0de00115,0x1ccb620204a86229005200213,0x316a4a020398a41880e000215,0x316a4a0e6188202900e200241,0x316a4a0e6290620800e400243,0x194b41c43080854b009600245,0x150a5912c31c2010c0d200251,0x194b41c20290624b0098002c1,0x192851c625b0202900a6002d0,0x98b4a82041c8331405c00503,0x316a4a0a4188e60800e600504,0x316a4a062080e62900e800505,0x316a4a0e6290620800ea0050c,0x250c5a8e6290620800ec00603,0x316a4a062080e62900ee00605,0x98b52507080c520c05a0060c,0x316a4a0a4188e60800f000904,0x2d28530a4398620800c00090c,0x316a4a062398a40800f200914,0x258b428e6290620800f400930,0x214b624e6080a418804c00c0c,0x218b4a8203986229004e00d00,0x298b320a4080e918809800d04]),
(0xe00e6bc3c066001e,[0xd223856a41400,0x158b3900209860,0x30ab3046911000],[16431,16407,18,20511,1196,21,1316,45,144,2,5,10,41,37,24591,33,25,29,13,24611,768],[0x316a4a0e6080a41880f600105,0x1ccc5a928290620800f8001c0,0x316a4a0e6188a40800fa00244,0x316a4a0e6290620800fc00e00]),
(0xb060ec08070c1df8,[0xc41480e451900,0x312b104871a000],[16431,16423,16419,1324,808,33,556,14,25,9,6,288,37,45,17,2,41,21,24607,29,544],[0x18ac5a928390620800fe00160,0x316a4a0e629062080100002a0,0x198b2a92839062080102004c0,0x198b515283906208010400c80])]

set_option maxRecDepth 9999 in
private def da_12_1 : Ds := [
(0x2c00cef8780e001f8,[0x2ccc0088919420,0xd223856a41400],[16431,16411,22,20491,6,2,25,14,24595,9,17,41,28715,768,29,24615,796,916,556,24611,45,33,1420],[0x316a4a0e4198a208010600608,0x158b5250419cc208010800700,0x316a4a0e4198a208010a00a08,0x298b4a0e62906208010200e00]),
(0xe3bf1f8000001df8,[0xc41480e451900,0x20ec018a220c20],[16419,30,26,20491,6,2,38,33,28715,18,14,9,21,24599,1024,45,152,41],[0x3169418aa20ce208010200248,0x316a494833990208010800a08,0xd8b508204a0e629010c00e00]),
(0xf01cf780730001f8,[0xd223856a41400],[16411,22,20527,20511,556,14,25,6,2,17,20491,9,45,33,532,41,28715,768,1192,29,24611,300,1420],[0x24ca395810110312c0e800069,0x20ec5a9262906208010e001e0,0x2d4743126290620800fe00380,0x316a4a0e62906208011000580,0x298b49d062906208010400680,0x316a4a0e62906208011200700,0x316a4a0e3118a101011400809,0x158b5250419cc208011600e00]),
(0x1c7fe00000007bfc0,[0x1d89088c02a060,0xc41480e451900],[12327,34,30,20495,10,6,2,37,28715,796,25,22,18,13],[]),
(0xb04c18007b03e1f8,[0x2d8a0046722440,0xd223856a41400],[16431,16427,16423,1064,292,6,2,41,33,9,14,24595,17,37,29,21,20511,45,28699,25,640,296],[0x19855a0ea4906208011200260,0x198b2a9283906208011000580,0x312b428e531062080100008c0]),
(0x1064c18027b03e1d8,[0xd223856a41400],[16431,16427,20519,20511,548,2,45,20487,41,5,17,1052,37,33,25,13,24603,296,392,9,29,21,684,788,164],[0xc4c5a0e5219490801140020c,0x316a4a0e62906208011800211,0xd825a0ea498a408011400260,0x316a4a0e62906208011a0040c,0x314b4a0e3110c508011a00860,0x316a4a0e62906208011c00c11,0x316a4a0e62906208011e00d10,0x526028e56110b1880e800d80,0x316a4a0e62906208012000e10]),
(0x30c0c18027b03e1f8,[0xd223856a41400],[16427,16423,20527,1068,676,37,788,41,296,6,9,14,2,45,33,25,17,28691,29,21,20511,804],[0x316a4a0e629062080122000a8,0x316a4a0e62906208012400260,0x3169518a83906208012400580,0x258b518a31110101c11e00609,0x18ac5a9283906208012600618,0x2d8a4a0e62906100812000809,0x19855a9283906208012800860,0x316a4a0e62906208012a00940,0x198b2a0ea4906208012800980]),
(0xa84e18023981b31e,[0xd223856a41400,0x2d8a2846712400,0x258b2144119800],[16431,16423,20523,548,428,10,2,5,37,20487,13,17,45,24611,29,684,33,25,21,41,928,168,940,420],[0x316a4a0e62906208012c00a05,0x316a4a0e62906208012e00a0c,0x316a4a0e62906208013000a24]),
(0xc84e18023981b31e,[0xc41480e451900,0x258b2144119800,0x316a2846712400],[16431,16423,20523,548,1040,10,2,172,5,45,25,17,24591,21,33,13,784,41,37,29,24607,420,1160],[0x148b62927320620800fc00190,0x8eb32864414014b00ce00a05,0x19874a16a290201880f200a60]),
(0xe0487800f6063fc0,[0xd223856a41400,0x258b0808329840,0x2d8910c812a800],[16431,16423,20523,936,684,18,37,10,13,412,21,2,25,5,29,20487,45,41,33,172,768,28707,420],[0x316a4a0e62902018813200a11,0x31265a0ea2906208013200a14,0x1d8b524c82906208013400a30]),
(0x10a487800fe063ec0,[0xd223856a41400,0x31661850929c00],[16431,20523,20519,20511,2,20487,41,5,768,25,45,21,684,296,33,17,1052,37,272,29,520,9,1324,13,420,1292,928,1172],[0xc4c5a928398a408013600214,0x316a4a0e62906208013800228,0x316a4a0e62906208013a00829,0x196728d8a111280800d200843,0x114c4a0e21982502c12c00861,0x2d8a4a0e61882029012c00941,0xd8b525073148208013c00960,0x1c4b328640052c4140ce00981,0x25865a0ea29062080132009c0,0x316a4a0e62906208013e00c28,0x98b52123290e608009600c88,0x316a4a0e62906208014000d20,0xd8b12928398a408014200d80,0x218a598e9188a40800b800e08,0x316a4a0e62906208014400e20]),
(0x10ac87800fe063e80,[0xd223856a41400],[20527,20523,20519,20511,676,28,37,17,512,41,9,428,45,29,928,5,296,1,25,768,13,1164,1432,1172,520,1412,172,33,21,552,1420,1292,1052,1296,896],[0x10cb51d282b0430040a200095,0x116651d2c2a0401840a2000c3,0x18871058a02d0928c0c6000d1,0x316a4a0e62906208014600115,0x316a4a0e62906208014800126,0x314b4a0e42986110014600143,0x16a4a0e620c222b011c00151,0x54b4a0e32180513011e00170,0x316a4a0e62906208014a00181,0x258b428e6080a41880be00183,0x256c428e0098a32080be00185,0x258b42825188e02180c800186,0x24c51216c2280309c13a00191,0x2cc53912c4280308813a001c1,0x316a4a0e62906208014c001d0,0x40641d4c4ac4419409600215,0x152208d0c5a8c03900c800226,0x30c43952b4280208c14a00228,0x19203850c5a88228c0be0022a,0x18093850a5b08510c0be0022c,0x316a4a0e62906208014e00234,0x4c041d4b4b04321409600243,0x212500d8b128c43840d600251,0x314b4a0e42986110014e00262,0x58b52408398a418815000270,0x316a4a0e62906208015200414,0x905091403256c38c1460042c,0x1d865a08a188a908012c00434,0x58b52500398a41880960048c,0x188a600470aca34240ce00494,0x1d4220d6c4180909412c00514,0x56a4a0e62906203014000530,0x30c43952b4280208c14e00584,0x316a4a0e62906208015400590,0x196c51d242a0611000a20060c,0x18eb10584029234140ce00614,0x2d4c4a0e52184118013a00628,0x8eb328644142c02415400630,0x8a8091493016760c1460082a,0x314b4a0e42986110015200842,0x1ccc5a0821a8a148012c00862,0x56c52506380a32080960088a,0x19446004b09ca81a40ce008c2,0x1c4a20d664300149412c00942,0x54b4a0e42986013014000960,0x30863952a42c0110c14e00982,0x314b4a0e429861100154009c0,0x198b51d28290620800a200a0a,0x2d8a4a0e62144308013a00a28,0x19671058a011281940ce00a42,0x967328654102062415400a60,0x1488119691b14700411c00c28,0x216a60809194243980d600c88,0x4663912a42d8510011e00d20,0x50601d4c4ac4419415000d80,0x194b6004409c692a00c600e08,0x256a395864106208014c00e20]),
(0x10e487800fe063cc0,[0xd223856a41400],[20527,20523,20519,10,20495,2,520,45,172,13,17,25,5,768,41,33,37,21,676,1052,1408,1288,936,424,29,928,1172,1324,1448,536,784,136],[0x118b525073146208013c00170,0x14b430e60a48510c0be00185,0x316a4a0e629062080156001d0,0x148641d4c4ac620800980021c,0xc93850a62c8510c0be00225,0x316a4a0e62906208015800234,0x14c441d4b4b02018809800243,0x314b4a0e42982018815800261,0x158b524883986208015a00270,0x314b404e6024a41880c2003a0,0x316a4a0e62906208015c0041c,0x1d865a08a188a908013000434,0x158b52504398620800980048c,0x1d4220d6c418a908013000514,0x98b525073148308015e00530,0x30c43952b4286208015800584,0x314b4a0e42982018815c00843,0x1ccc5a0821a8202a413000861,0x156c525063902018809800883,0x1c4a20d66430202a413000941,0x96c5250531c2020c15e00960,0x30863952a42c2018815800981,0x10e54194c4ac6208013c00d20,0x150621d4c4ac6208015a00d80,0x30c43952b4286208015600e20]),
(0x10e4878033998301e,[0xd223856a41400,0x1189394401a820],[16403,20527,812,1296,680,10,2,5,152,17,41,29,13,24591,37,21,928,45,20519,144,520,24611,33,25,1448,676,1052,768],[0x192c5904509d0a00c13a00095,0x2d8a4a0e6188a408014e00215,0x148c5a928398620801600021c,0x2d8a4a0e6188a408015800234,0x1d865a08a2a46208012e0041c,0x316a4a0e62906208016200434,0x1488599893a84308013000494,0x58b5212039862290098004b0]),
(0x12a499800fe01bec0,[0xd223856a41400],[20527,20523,20519,2,20487,5,428,37,24595,45,168,164,9,780,1152,284,13,904,1296,29,24599,41,1428,21,25,17,33,520,20511,1052,1280,928,1048],[0x316a4a0e62906208016400094,0x10c71058a02ca34240ce00095,0xd42610cb2a0e9080096000cc,0x316a4a0e629062080166000d4,0x316a4a0e62906208016800148,0x2c4951868214ec0801320014c,0x158958c48310ea08011e00154,0x316a4a0e62906208016a00168,0x98b525073148308016c00170,0x18893a8a810d6c0800e000184,0x152b1b044320ea0800aa0018c,0x10a96096830cea08013000194,0x304951868214eb080168001c0,0x2ca95188810cec080130001c4,0x25862216a188e5080162001c8,0x304951868214eb08016a001d0,0x250500d8b128e13100d600215,0x316a4a0e62906208016e00221,0x298b4a0e43146208015800223,0x298b4a0e43140218414e00229,0x62424253116a3b016e00231,0x5804a16a290e61880ee0024c,0xc4c5a928398a408017000254,0x10624a8a74198b08015000268,0xd8b52448398a408017200270,0x304951868214eb08016e00411,0x284959068298ec08015800413,0x316a4a0e62906208017400414,0x296960808198e409412c00415,0x14811569218233b016e00431,0x284959008298ec18414e00491,0x2969608a8198e408013000494,0x316a4a0e62906208017600514,0x56921d8a3200518817200530,0x18893a8a810d6c0800de00584,0x116911d8a320a308015000590,0x156c51923410470800ac00603,0x256a608061a0a409c12c00611,0x29634a0e42998208016a00614,0x248c518a240c0b09c12c00621,0x8eb328644158908014000630,0x304951868214eb08016400828,0x10623a8a1581864240ce00829,0x19874a16a188a40800e000848,0x114c4a0e21996508013000868,0xd655192c410470800aa008c8,0x304951868214eb08016600928,0x2d8a4a0e61888508013000948,0x154b4a0e32184c08011e00960,0xd2c12ce4414ca08009600988,0x2d8a4a0e629062080132009c0,0x304951868214eb08017400a20,0x288c4a0e230c0b09412c00a21,0x288c4a0e230cab08013000a28,0x19874a16a188a40800de00a48,0x304951868214eb08017600a60,0x1c6222d21501864140d600c21,0xc8b620aa31d2208017000d20,0xca4129074998b0800ee00d80,0x284919188314eb08016a00e20]),
(0x281d800fcc6183fc0,[0xd223856a41400],[20527,20523,20511,26,18,10,2,680,29,5,428,424,45,1176,41,1024,37,33,1416,21,13,152,1288,1060,1184,1424,1296],[0x92a3206c214203ac17600051,0x2ce6514624102062415400055,0x292c42cc72902018805200143,0x92a3206c214203ac17400151,0x949418eb214201b017400251,0x29895a0622902031c052002c1,0x316a4a0a41882039817800301,0x314b424202906239813400303,0x316a4a0623982029017a00311,0x98b525073142020c17c00330,0x314b424e61882029017800340,0x2d49418ec1882029012e00341,0x314b424a43982018817a00350,0x316a4a0e629062080134003c0,0x316a4a062398a408017e00414,0x316a4a020398a418815000415,0x316a4a0a43986208015a0041c,0x316a4a0a4188e608018000434,0x148b53128080e61880ec00503,0x316a4a0623982029017200511,0x98b5242041cc520c18200530,0x314b42420398a418817e00814,0x314b424203986229015a0081c,0x314b42420188e629018000834,0x2d4c324823a0a308015000854,0x96c4a88341cc508018200a30,0x314b424a43982018817200a50,0x156462862080e64a00ec00ac0,0x258b520e62906208004000c0c,0x298b394203248818813c00c14,0x316a4a0e62906208018400c30]),
(0x20a487800fe063ec0,[0x240509c6222d00,0x25861848b28800,0x2d861850929c00],[16431,16423,20511,676,548,2,37,156,45,21,13,428,41,5,29,33,272,25,17,9,1068,928,152,768],[0x316a4a0e62906208018600428,0x2d8a4a0e62144308013e00a28,0x96a618893a0a308015000a60,0x218a598e9188a40800b800e08,0x316a4a0e62906208014400e20]),
(0xe199ff00c0003fc0,[0x1ccc004a322040,0xd223856a41400,0x1cc81848c28800],[16415,26,20515,20495,10,18,24599,13,29,21,2,20487,45,5,33,1416,41,37,664,28715,1192,428,408,912,1024],[0x316a4a062398a4080142000d4]),
(0x318087800fe063fc0,[0xd223856a41400],[16423,20527,1068,420,10,18,2,13,164,37,41,5,28695,25,21,33,45,896,29,804,424,1308,1288,768],[0x2ce64a18a2902018814400091,0x1c4b328644142c02415400215,0x24ea620cb2902018805200243,0x1c4b328644142062414000251,0x1d8b524c82906208018400270,0x316a4a0e62906208018800580,0x24cb620ea290620800520060c,0x1c643284b4158908014000614,0x4095a18a290e618818400630,0x2d8a4a0e62906208014400814,0x30e64a16a2902018818800940,0x1d8b329282906208018a00980]),
(0x544718027a1381f8,[0xc41480e451900,0x3169104c522800],[16431,16423,20523,420,300,6,2,9,45,17,33,24611,37,13,928,25,556,29,21,41,804,1068,808,532],[0x106b6152641d4208010a000a8,0x11881a927598a208010a00580,0x254b608a3220c101c13000a11,0x2584518a858c4101c13000a41,0x11883ac69518a208015e00a50]),
(0xc44718027a1381f8,[0x2d2c0808a31440,0x152c080871ac40,0xd223856a41400],[16431,16423,16407,20523,808,37,420,21,6,2,13,20491,25,9,17,1152,33,916,556,45,28707,41,29,292],[0x11691a905618e208010600580,0x316a4a0e62906208018c00a30]),
(0x33010f1887c0c61f8,[0xd223856a41400],[20527,20519,1068,22,20507,14,6,2,25,300,9,1316,45,41,800,1408,33,1044,29,17,932,540,276,908],[0xd283944b5188103016a00029,0x1984114e95a1430801320002b,0xd283944b5188103016800129,0x24cc52d031040521c0d400161,0x2984114eb4a0c100c13200229,0x316a4a0e4198a208018e00288,0x218621d231296101414200289,0x316a4a0e62906208019000298,0x25883a9662906208012600498,0xd8b525073148208019200518,0x11494186c59ca208016c00528,0x218b524e62906208019400560,0x316a4a0e4198a208019600608,0x316a4a0e62906208019800618,0x2d28398aa6106208018c00628,0x20eb4a984198a208005a00660,0x254b3a184198a208005400680,0x218552ce41a4c208015e00688,0x29283944b610c100c17400829,0x14e44ad41020c313017000889,0x158b5250419cc208019a00898,0x192a3a16100c4523018000901,0x316a4a0c520c4708016000903,0x112a2a161018e313017e00909,0x194b2a5841a0e208018200918,0x316a4a0e62906208019c00920,0x29283996c20c4101412e00921,0x316a4a0e62906208019e00928,0x2d28628e62906208019800960]),
(0x2284598033991831e,[0x15693846413000,0x152b2046713000,0xd223856a41400],[16431,16423,16407,20511,804,37,536,45,5,10,24591,2,13,20487,1436,29,33,24619,404,24611,41,21],[]),
(0x23c6006798ce001f8,[0x1945104881b000,0x14ca404801b040,0xd223856a41400],[16427,16411,22,20515,936,25,1436,532,14,45,17,6,2,300,9,29,1184,41],[])]

set_option maxRecDepth 9999 in
private def da_12_2 : Ds := [
(0x1607000f70607bfc0,[0xd223856a41400],[16431,16427,20515,808,920,18,684,45,33,10,6,2,21,37,412,29,13,25,41,424,1184,1424,1280],[0x298941d6620c4101412a000c1,0x1ccc5a928290620801a0002c0,0x316a4a0e6290620801a200310,0x1d865a928290620801a400380,0x316a4a0e620c410141a600441,0x316a4a0e6290620801a8004c0,0x316a4a0e6290620801aa00910,0x316a4a0e6290620801ac00b00,0x2c6a4a18629c4101016c00c11,0x1d0c5a8c92906208019200c30]),
(0x307b018070e07bfc0,[0xd223856a41400],[16427,38,20495,10,6,2,30,22,18,13,28699,25,24611,41,1280,45,420,1436,33],[0x2d0629d841a84102412800091,0x2d2a620e5218620801ac00290,0x2568390662a84103005c00611,0x316732925220620801a400890,0x25883ad46290620801ae00980]),
(0x2c04c0876730c61f8,[0xd223856a41400],[16431,20523,20511,556,14,22,6,2,9,300,1052,45,17,41,25,37,804,1172,33,1408,640,1420,1280],[0x2989418a759062080124001a0,0x2d8a498a8390620801a600320,0x316a4a0e6290620801b000380,0x316a4a0e3118a10101b200409,0x20ec5a926290620801b400580,0x116a4a0a3118e103017a00809,0x314b3a501018a418813c0080b,0x196a4a0e520c4103017800819,0x2d2a320e56106100811e00829,0x118b52468398a208017c00a18,0x314b3a504198a208016c00a28,0x21275a984198a208005c00a60,0x2c8a49d831190101417a00c09,0x316a4a0e6290620801b600c18]),
(0x24c4c087e700c61f8,[0xd223856a41400],[16415,20527,1068,796,22,14,6,2,9,20491,17,41,1280,37,24615,33,45,296,29,28691,25,1172,1440,908],[0x14cb520e960c8208019e000a8,0x2ce65212311481030140000a9,0x14cb520e96106208019c000b8,0x31075a544198a208015e000e8,0x316a4a0e6290620801b800228,0x1d8a4a166290620801b600298,0x1d8b510a930d0208019e002a8,0x24ea5a184198a2080050002e0,0x2d8a49c831190101417200489,0x106a5a5862a0e208018200498,0x316a4a0e520c410181ba00501,0x24e6521831148102c18800901,0x218b524e6290620801bc00b00,0x2cea4a186290620801b000d00]),
(0x3c001e7070e07bfc0,[0xd223856a41400],[20527,20519,34,30,22,18,812,37,10,6,2,428,1308,41,45,25,13,1408],[0x2d49315841a04101c1b600091,0x2d49399852206208018400093,0x1d493156820c410301b0000b1,0x316a498a41a04101c12600191,0x118b52507314620801be00470,0x316a39925220620801c000490,0x316a39928290620801c2004b0,0x218b51cc52246208019200590,0x2d4c3148941c6208005e00780,0x316a29067324410201c400811,0x316a104083a4c520c18200813,0x214b10409398a41b01c400831,0x1d8b3148a4a0620801c600870]),
(0x228e1c0135840f1c,[0xcab4904839820],[16431,16427,16423,20515,548,37,656,41,45,936,5,33,20507,29,24591,21,17,13,152,1,20491,9],[0x40c59cc8208aa1a40f600045,0x316a4a0e6290620801c80004a,0x58059cc8524a41880f600070,0x58b02928398a41880f6001c0,0x218b524e6290620800c800e02,0x58b52500398a41881ca00e08]),
(0x4a0e1c0135060e1e,[0xd223856a41400],[16431,16427,16423,20515,548,37,272,45,41,656,1,172,33,21,2,25,13,5,788,9,20511,392,29],[0xd8259cc8524a40800fa00070,0xc4b611263a0aa0800fa00094,0xd8b12928398a40800fa001c0,0xd27230c8588aa0801ca00e08]),
(0x78660438c066331e,[0xd223856a41400],[20527,20523,20519,2,168,18,10,21,5,668,932,37,45,41,29,25,33,28687,1440,1304,1168,1280,13,912,1408,920,20515,936,768,144],[0x1c86509611b10502414c00015,0x31275a146188a40801ca00017,0x316a4a0e6080a41881ca00035,0x316a4a0e6290620801cc00055,0x1d8a30c8b12505080132000d4,0x1cca62169188a408004c000f0,0x314b39928290620801cc00115,0x1d66530891890508015600144,0x116a4a0e6080ac10c1ca00145,0x30ca4a167290201880c20014c,0x24e46196240caa0801ca00154,0x98b52507314830801260028c,0x1d6a314626250408011e00294,0x212662967188202900d4002b0,0x1d4c22cc31250508013200314,0x1d465a588188a408004c00330,0x1d8b32149080a418804c00443,0x1cc460d4b0810512413200445,0xd695090c080a43981840048c,0x316a4a0e6290620801ce004c0,0x2187590aa1892608013c004c4,0x1d6c524c8080a418804c00903,0x1c8652d830810512413200905,0xd2b43142080a439818400a0c,0x314b39928290620801ce00b00,0x20ec2a9641892608013c00b04,0x218b4a8c7290201880d400c03,0x1cc3595420810462411e00c05,0x948625670808331412600c0c]),
(0xad073043e06321c,[0xd223856a41400],[16431,20523,20519,20515,804,45,940,520,256,33,21,20483,5,37,41,25,29,156,17,1,9,13,672,1196,296,20,24591,1304],[0x40c5a928398a41881d000015,0x820424a71b0c45a81480001a,0x828015275a8c41b014800029,0x58b524e83144020c0aa00862,0x964515804a0e30980be008a2,0x114b130600a4e53200be00922,0x1ccb6148100d0a48813a00982,0x487328a010d0b4b015400988,0x1ccc590a14890a00c13a009a0,0x216c52441398650100ce00a42,0x502280ca38c895b014600a48,0x1ccc22ca008d0a48814e00a82,0x4c7230a21810a4ac13200a88,0x5051180a5b08938c14600c48,0x216a60921010653980ce00c60,0x4c4395824ad0a18013200d08,0x1cc4615604890a08c14e00d20,0x198959d48290620801cc00e08,0x218b524c7290201880be00e40]),
(0x4ad073043c06321c,[0xd223856a41400],[16403,20527,1196,1296,1040,17,804,41,9,928,25,1,37,156,29,296,33,21,5,45,8,144,20503,13,784,24591,1440,1304,1160,1412],[0x94720d285858029814800029,0xc4451580424eb3040be00055,0x316730d28508202901480005a,0x258859547310620800ce00093,0x403308ac3a9245a015800095,0x156c22849098e30200be00132,0x316a4a0e6290620801d200192,0x148c4a0413a8c302c12c00194,0x2d4861127100a6184146001b0,0x2d8951903080a438814600415,0x312758941010683141d200454,0x256a60901010653980ce00470,0x152220d805a8c809c12c00514,0x4c50106b4292261c15800530,0x58b52507300a41881d400a08]),
(0xc1d073040e06331e,[0xd223856a41400],[16419,20527,1196,804,416,10,18,21,2,33,152,5,13,41,640,45,37,29,25,20523,808,24607,684,1424,1152],[0x296c42487184a610014600115,0x148c4254b398201880ea00183,0x92b32903080853b013200185,0xd8a5a122080a43981340018c,0x212b31d4c290201880c2004c0,0x24cb62147080622901600050c,0xd481192762c8508015800514,0x15482312b080623980c000530,0x1d8b51928290620801d600a40]),
(0xca5193048c018cde,[0xd223856a41400],[20527,20523,20519,2,552,912,17,684,9,33,29,1044,21,41,428,37,13,45,25,808,5,292,1160,804,1304,1420,24583,672,288,540,412,1176,1428,1296,908,1032,1408,1280,1152,1024,896],[0x2d8a4a0e6290011881d200099,0x258859547310620800d20009c,0x2d8951d06004a41881d200125,0x250562966208e30800d200134,0x56a4a0c03b0a418812e00183,0x16951901290ec10c12c00185,0x16a4a0c13b0a410c12c00191,0x4074a88c5a0c518815c00194,0x2d2c3a900314241881d200245,0x24a85316431c430800d20024c,0x54b424c70158418812e00283,0x12b3290509c8c10c12c00285,0x14b424c70958410c12c00289,0x4e05248b6190518815c0028c,0x2d2762140090c51881d200451,0x256a61503110e60800d200470,0x548599276100518812e00503,0x1265a1452302710c12c00511,0x148599276102510c12c00521,0x4ea0112b4158618815c00530,0x2ce943141018851881d200829,0x254b2b10219c860800d200868,0x50a32d2c3808518812e00a03,0xc942d442858710c12c00a09,0x10a32d2c3848510c12c00a41,0x547201285b0a618815c00a48,0x5065256c214e018812e00c03,0xc84a96461ca110c12c00c21,0x1065256c214e110c12c00c41,0x48a49c0542ccc18815c00c60]),
(0x1285070c439903fc0,[0xd223856a41400],[16431,20523,20515,20511,10,20495,2,41,5,156,29,13,33,21,684,17,20507,45,536,1032,896,37,1324,172,1152,25,416],[0x148c5a928398620801d800250,0x316a4a0e6290620801da00450,0x2022280ca490e35b014600825,0x18ec22d494142018815c00883,0x2d2c518471a020290162008a1,0x18a94114c10c2059c16200981,0x96a4a0c3290ec08015800984,0xd8b52502398a408015a009a0,0x150649d8452c6208014200d20,0x30e4329694146208015600e20]),
(0x12a519034c8703ec0,[0xd223856a41400],[20527,20523,20515,2,20487,29,5,256,17,24599,9,428,808,25,536,37,13,908,160,136,45,928,1436,1296,904,33,21,41,1024,544,1172,520,20511,676],[0x150c524411ac8031c0ce00055,0x1588525641882031c0ce0008d,0x4140d463ac854b014a00095,0x258b428a7188c40800cc00107,0x258b3a8411a0043141d200115,0x256c3a900188243141d200185,0xc439562428234b014a00191,0x8e322d095158608013e00194,0x158b5250439862080150001b0,0xd8b50928398a40800e80024c,0x404515864ad0718814200254,0x8c828d4962ce40801ca00268,0xc4b424ca214ec08013200270,0x480515684b0c71881420028c,0x1483388cc5216908015000294,0xd62424a72194c080132002a8,0x947230c540d6908018c002b0,0xd8a5a448290e60800f200443,0x316a4a0e6290620801dc00450,0x316a4a0e6290620801de00451,0x1c69409462158b08015800470,0x14811804c52d0931c0ce00511,0x50649d8452c0518814200530,0xcea230cb4144908013200630,0x1d8622d494146208015800650,0xd4c5a487289060800f20080b,0x314b4a08329cc20801dc00888,0x314b4a08329cc20801de00889,0x1d23408ac228cb080158008a8,0x1424181685098931c0ce00981,0x4c849d6053085188142009a0,0x1ccc22ca34292208015800a88,0xd47230a24196908013200aa0,0xd05390cc525620800e800d20,0x2087525662b0430801ca00e20]),
(0x278207f00c061b31e,[0xd223856a41400],[20523,20515,1192,26,928,18,10,2,29,164,33,13,21,680,5,45,1048,24623,1296,37,41,428,904,640,1416,1152],[0x1c83328205b04941416600015,0x1cca20d6c0810512416600045,0x188b2818708d0a48814e00055,0x24833282062c472a016600115,0x188b28d870810a48815800145,0x2ce953020291061880ca001c4,0x29875a4a4418620800d400213,0x1c83328205b04941416400215,0x18a322c2061d2242815800415,0x2d4c3a4a4080624180ca00431,0x24ca20d8b080a811c16600445,0x316a4a0a4188203981e000601,0x316a4a0e6290620801e200603,0x116851462080c74b014200605,0x1d6a618a44a0201880ec0060c,0x192851ca45b0201880e400610,0x1d4922c206186241415c00611,0x192851c625b0850800e200614,0x290962ca4398620800c000630,0x1cca20d6c0810512416400845,0x296961d06290201880d40084c,0x1d865a928290620800ec00903,0x31285a862290e60801e000904,0x11455a0201892c31c14200905,0x31285a8a4398201881e20090c,0x19474a16c290620800e400940,0x19474a16c188202140e200941,0x1c8b525860810518815c00944,0x298b424e6290201880c0009c0,0x92a5b02041cc520c19400a03,0x24c5430201888b51c17000a05,0x96c4a9070808331419400a0c]),
(0x260600271f4efe000,[0x1183080eb4a840,0xd223856a41400,0xc8c088eb4a800,0xc8b5312101c40,0x106062ce152440],[16431,16427,1196,680,548,14,17,41,908,21,28707,45,37,28699,9,6,25,33,20491,29,2],[0x18ac5a928390620801e4004c0,0x19854a16a390620801e400b00]),
(0x320b130c01e1adc0,[0xcab4904839820,0x989428c119400,0xd825a0c049020,0x218258ca051020,0x258a188e159800,0x2d8a1a0e149000,0x2989408e159400],[16431,16427,16423,16419,932,37,416,13,9,268,33,776,41,45,24599,5,172,29,24595,25,21,17],[]),
(0x1e078030301e7bfc0,[0xd223856a41400],[20527,42,20519,34,26,928,18,10,6,2,13,424,29,45,37,21,680,416,1176,1424,1408,1152],[0x30c520d6a4a04101c1e600051,0x30e62916a4a0620801e800053,0x118b52507314620801ea000f0,0x24c53ac835204103019800111,0x2ce6628a44a06208013400113,0x24833aca65204103019600151,0x28e6430a45a462080192001d0,0x31073152b20c4102819400341,0x18a462d4941c620801ec003c0,0x24eb3154820c4103019800441,0x2d8a399282906208013400443,0x24eb20d482984103019600451,0x290c399692906208019200470,0x316a4a0a4398620801ee00510,0x2ca63b0834284102419c00511,0x31285a8e6290620801ee00540,0x2cec2990a20c4102419c00541,0x216a3b126214620801aa00550,0x30c541c834ac4102819400c11,0x198b29107524620801ec00c30]),
(0x33801e0f7ffe00000,[0x18a4189414b000,0xd223856a41400],[16411,22,18,20495,10,6,2,38,24619,41,25,1408,13,32803,30,33],[]),
(0x6398e3f3f71c0000,[0xd223856a41400],[20503,18,14,20491,6,2,26,42,34,21,24623,9,45,29,37,896,28711,680,268,512,280,1420],[0x28624ac20399852201e200109,0x2020524622918b3980ea0010b,0x2420520626148732c0ea00119,0x30c55a92820ce20801f000148,0x28204acc7291831201e000149,0x30c55a928390620801f200158,0x28c55a483104083b0194001c1,0xd8b52507104062901ec003c0,0x24eb20d48104062b019000441,0x2ce920d0a1040c31419000443,0x254820ceb3158208019000448,0x214c189662912101c16000449,0x2d0a20ce9618a208019000458,0x31285a8c51040419c1f000501,0x31285a8c51040720c1f200503,0x28c74ac20189052301e000509,0x24eb29948104041b018e00541,0x2548298eb20d8208018e00548,0x290c399691040520c19a00740,0x28835a4c541d8208019400d08,0xd075258b314820801ec00f00]),
(0x16009e0f736603300,[0xd223856a41400],[16431,16411,1324,408,10,18,680,13,21,25,24615,45,41,136,33,2,37,29,24611,5,904],[0x40a5a12c290e61881e8002c0,0x316a4a0e6188202901f400301,0x2c89520ec188202981f400481,0x58b52500290e61881e800d00]),
(0x14189e4c73e003300,[0xd223856a41400,0x1864846511c80],[16391,2,20527,1152,428,10,5,37,24619,13,18,29,20503,21,33,45,41,24611,20511,25],[0x1ccc5a928290620801f600283,0x316a4a0e6290620801f800340,0x196a4a0ec290620801f8004c0]),
(0x1503c140070ec61f8,[0xd223856a41400],[16431,16423,1068,292,6,2,14,9,24595,17,45,33,25,20523,37,29,24607,21,20507,41,640],[0x106762968498a20801f2002a0,0x3169428a731062080100004c0,0x256c428a73106208010000520,0x11871ad49418a20801f200940]),
(0xc6387330061e001e,[0x240509c6222d00,0x31051882a01c80,0x1588590411a800],[16419,16407,18,20527,1196,21,144,2,33,13,10,420,5,29,37,25,904,45,156],[0x30e951968080a41881f800540,0x1d8b51928290620801fa00e00])]

set_option maxRecDepth 9999 in
private def da_12_3 : Ds := [
(0xa81606c23860031e,[0xd223856a41400],[16431,16427,16411,1196,932,45,152,2,29,37,10,13,20495,5,41,20515,33,16407,25,512,17],[0x4c049d0c5a8622901f8000b0,0x4064a0eb628622901f800150,0x4cb4292c01ca41881f800700,0x5664254061ca41881f800a80]),
(0x1481606c73860031e,[0xd223856a41400,0x196c00464128a0,0x2cca10c0809580],[16431,16427,16411,16407,1192,41,404,10,25,13,2,20487,5,37,21,33,24611,29,17,24607,45,1440,784],[]),
(0xe0178f333006001e,[0x148c0806712cc0,0xd223856a41400,0x10a75b00330440],[16431,16415,1324,412,10,18,648,21,13,2,20487,45,41,5,29,25,28711,664,24611,800,156],[0x148c5a928398620801fa001c0]),
(0xb8178f383006001e,[0x1d850806612c80,0xd223856a41400,0x15874100309840],[16415,16407,18,20527,1040,21,172,2,33,5,10,20495,13,640,25,24619,29,648,28711,41,796],[0x196852587080a41881f8002c0]),
(0xc609e3f436780000,[0xc4c004e541880,0xd223856a41400,0x860614e132080,0xc4c014e132080,0x10a14316302840],[16407,18,16399,10,20527,1032,13,812,21,45,1296,25,37,28711,29,33,41,2,20487,24607],[]),
(0x62160631f16c3000,[0x22590c351580,0xd223856a41400,0x24530a359840,0x2a230cb11460,0x298b1050049860],[16431,16427,16403,1064,272,41,776,9,5,136,2,17,45,37,1196,24607,13,384,640],[]),
(0x1481606c1f1e98c00,[0xc4132c8c01540,0x96128d4401980,0xd223856a41400],[16431,16427,16399,10,20507,13,20503,41,532,25,2,20487,33,21,1064,37,5,24615,45,28703,29,172],[]),
(0xb018e3f1f70c0000,[0x404388ac19960,0x805584c461c60,0xd223856a41400],[16431,16407,1196,276,6,2,9,14,20499,45,29,37,24619,896,28707,33,25],[]),
(0x7e21ecff00000cc0,[0x1ccc10d4129000,0xcec008a821820,0xd223856a41400],[16415,26,16399,10,20503,18,29,2,20487,5,21,37,28719,45,41,24619,33,13,1032,936,28711,1304,400,896],[]),
(0x1885800f636663300,[0x54b20066130a0,0x56a3146413000,0xd223856a41400],[16431,16427,16391,2,20507,5,1064,10,13,20495,25,17,684,33,37,28711,41,24607,45,21],[]),
(0x2c00ce9f1fc0c6000,[0x44b390c32b000,0x560110c72b060,0xcab4904839820],[16431,16395,6,2,20511,1196,9,22,20507,14,20499,29,45,1052,37,25],[]),
(0x2885800f636663300,[0x40a5b08329840,0xd223856a41400],[16431,16391,2,20523,1196,5,384,10,13,45,37,24611,21,768,17,33,25,29,920,680,41,512,796],[0x148c5a928398620801fc00510]),
(0xc78fe7f70e000000,[0xc41315043b000,0xc41480e451900],[16399,10,6,2,20515,30,38,13,32811,22,18,20507,41,25,45],[]),
(0x18ffc000003effc00,[0x25073088128c00],[12327,34,20499,14,10,6,2,26,22,29,28703,17,932,45,41,37,1324],[0x316a398a448c410201fe00321,0x298b4a0e62906208020000c00]),
(0x2606004fb01f83fc0,[0xd223856a41400],[16431,16427,20515,680,18,10,6,2,20495,13,21,45,41,684,37,29,796,28703,1408,1280,424,28711,1424],[0x298b31d28290620801ac001c0,0x2d8a4a0c7290620801a8002c0,0x296c4a0c7290620801ac00340,0x2d4c31d28290620801a800380,0x316a4a0e62904100c20200411,0x1ccc4a16a290620801fe004c0,0x314b399282904100c20200811,0x1d865a928290620801fe00b00,0x298b398832a44102020200c11,0x316a4a0e62906208020400c30]),
(0x38003ee0e03effc00,[0xd223856a41400],[16431,20519,34,1312,556,14,10,6,2,26,22,17,29,37,45,32799,41,1408],[0x2d49430a438c4101820400121,0x316a4a0c53906208020600520,0x2d4c4a0e62906208020800700,0x256a398a440c410301c200821,0x316a41cc54882020c17c00823,0x256a3990520c410301c000861,0x298b4a0e6290620801be008e0]),
(0x584c1801f1efbc00,[0xcab4904839820],[16431,16427,16423,1064,548,41,912,17,37,20495,10,6,2,29,33,21,9,45,25,28699,656],[0x148c5a9283986208020a000b0,0x316a4a0e62904100c20c000c1,0xd6a4a0e62904103020c00121,0x296c414c449c620801a200230,0x1584329093ac6208020a00260,0x29686112531c620801a200490,0x1586224ea42c6208020a00580,0x14cc5a5474106208020a00940,0x28ec418a922c620801a200a40,0x29075a4c42b0620801a200d00]),
(0x3c00c0601f3effc00,[0xd223856a41400],[16427,38,20527,1060,30,22,41,812,14,10,6,2,33,25,20499,17,45,1308,1428],[0x30c52290938c4102c20a000a1,0x28eb6148648c410201a800221,0x31073256520c4102819200681,0x316a4a0e6290620801ea00780,0x31273148858c410281a000821,0x1d862ad494106208020e00860]),
(0x30007fc03f7ff8000,[0xcab4904839820],[12335,20519,1068,30,26,20503,18,21,14,10,6,2,33,684,45,41,37],[0x292c5a0e62906208021000600,0x316a498a820c4101c21200841,0x2d286148a188203981c200843,0x216a49cc520c41030206008c1,0x298b4a0e629062080214009c0]),
(0x2606003f3f7ff8000,[0xd223856a41400],[16431,16427,1196,34,680,18,14,10,6,2,37,26,21,29,45,41,32799,1440,1304],[0x316a4a0e620c4101421600141,0x2d88314ea20c4102420600441,0x2d4c4a0e629062080218004c0,0x2d0c3a8c520c4102420600901,0x2d8a399282906208021800b00]),
(0x7f9feffff0000000,[0xd223856a41400],[20511,26,22,18,14,10,6,2,34,38,42,29,36911,45],[0x316a4a0e629062080070000ff,0x31283acc520c4102821a00101,0x310732ca41882052421400103,0x30e62ac831040a4a01be00107,0x314941cc520c4102c21c00301,0x30e64a0a4188205a821800303,0x296941cc520c4103021a00701,0x218b524e62906208021e00f00]),
(0xffbffff000000000,[0x1862290e103100,0xd223856a41400],[16419,30,26,22,18,14,10,6,2,41007,40999,1316],[0x316a4a0e62906208021e001ff]),
(0x99c78c3cc618001e,[0xd223856a41400],[20511,26,20503,18,10,2,20495,29,152,5,21,144,904,24623,896,13,648,41,33,1196,24619,408,400,640,24611,45,37],[0x10ab520620812c31c0f200035,0x10aa5a12c31c620800f200053,0x10aa4990b10cec0041de00055,0x114542d2c31c201880f20005c,0x11482ac201892c31c0f2000c5,0x9696282020d0731410e00330,0x96c4a9073142020c10e00503,0x316a4a0e62906208022000700,0x98b525073148308010e00a0c,0x314b424e62902018822000b00,0x98a5a4830810731410e00cc0,0x31485a420188e629022000d00,0x310a4ac20188a439822000e00,0x218b524a4188e60801f600f00]),
(0x20a1864fb31983200,[0x40629c4c19160,0x1d0b2994402460,0x5871988b28800],[16431,16391,2,20511,20507,5,20503,45,24619,21,13,424,41,33,37,24615,9,17,24611,29,25,20499,796,920],[0x316a4a0e62906208022200428]),
(0xc393f6718c0c6000,[0x82c380c42a060,0xd223856a41400,0x4c284e620d00],[16395,6,2,20515,20511,22,20507,9,14,25,17,20499,45,1428,268,41,768,28715,28711,37,33,29,812,556],[]),
(0x3ff1e7070e000000,[0xc2c2192540040,0x25073088128c00],[12303,10,6,2,20519,34,30,13,20507,22,18,37],[]),
(0x8520b30c02760f0c,[0xd223856a41400],[16431,16427,16423,20511,20507,45,41,20503,37,164,1,9,300,21,17,29,8,25,24611,13,5,20499,388],[0x5805a8e6208a91a022200105,0x40c5a8e62092540c2220010a,0x58b028e64a0a418822200130,0x316a4986141c450101c8001c0,0x198b52507290620801c800f00]),
(0x102a0b30c02760f1c,[0xcab4904839820,0x2d45090e819980,0x29670b0a9190c0],[16431,16427,20519,1068,20511,45,160,5,33,552,24587,41,37,13,17,21,420,25,29,9,1,20507,20503,940],[0x8c5425446016309c1d200c0a,0x204359181498e50281de00c30,0x206222d26604e50281de00cc0]),
(0x30520b30c02760f0c,[0xd223856a41400],[20527,20483,20523,680,1152,532,21,1,41,292,37,29,45,940,9,13,920,33,1028,20487,5,796,416,1296,25,17,8,1036,160],[0x58b524e82980220c11c00053,0x18e51050c5906a4801c800066,0x18a700d8442d420a41c800099,0x58b525073148300811c000ac,0xa112069598ea61013a00107,0x316a4a0e6290620802240010a,0x180b51cac0a5041881d20010b,0xa11212332d843a813a0010d,0x180b51d85484624101d20010e,0x56c4a8063a04321413e00113,0x180a59cac209011a41d20011a,0x180a59d85110694041d20012a,0x56c4a8c041c8510c13e0012c,0xc71902b6204951413a00132,0xc7191614314512413a00138,0x314b424a43984300422400205,0x19603a8292b08810c1d200207,0x6621d250ad8242813a0020b,0x19603a921614432201d20020d,0x25408cb48c8c51c13a0020e,0x58b524e80186229013e00243,0x19403ac822b02848c1d200245,0x19403ac44615230a01d200285,0x58b52507300a418813e0028c,0xe620d880ad222a813a002c1,0xe620d0c584aa48813a002c4,0x12b53065098e241013a00303,0x1925409616014321c1d200305,0x18a9121805846a3901d20030a,0x12b530a33050438813a0030c,0x28289663b14322413a0041a,0x28288cb61c8950c13a0042a,0x31485a4a41844701822400430,0x19670282940c851301d200432,0x1967029211a04c2141d200438,0x58a5a4e81106029813e00452,0x194702c8240c254b01d200470,0x58a5a507208a618013e004a8,0x194702c441a12c0941d2004b0,0xe430d88129212ac13a004d0,0xe430d0c508ab48413a004e0,0x18a24a1805106b3841d20050a,0x16c4a8263a04321413a00512,0x16c4a8c141c8510c13a00528,0x19282896119d4c2001d200530,0x408289663b14322413e0060a,0x4a8209663b1401a411c00642,0x4a8208cb61c6950011c00688,0x448281443b16332413e006c0,0x101114ec5986a49013a00845,0x54c4ac443a00331413e00851,0x102094ec5106b49813a00870,0x1011158732d241a813a00885,0x54c4ac8241cc500c13e008a4,0x10209587229261ac13a008b0,0x310a4ac61290e2300224008c0,0x18eb501030a4a46081d2008c1,0x18eb50068485822901d2008c4,0x18ea58103208a16241d2008d0,0x18ea58068111892841d2008e0,0x500114ec5986a49013e00905,0x505110ec5980a48c11c00911,0x5051118732d2302811c00924,0x502014ec5106b49813e00930,0x1845425446016309c1d200a05,0x18b524e80986229013a00a41,0x18b52507304a418813a00a84,0x1909114675858a0101d200ac0,0x18482a54419d6c0801d200c30,0x18a5a4e81106129813a00c50,0x18a5a507208a618413a00ca0,0x1902494675118b0041d200cc0,0x198b52507290620801c800f00]),
(0x621492cc0311c0de,[0x2d00230a908d40,0xd223856a41400,0x216520c020a980],[16431,16427,16419,20519,288,33,168,2,41,5,13,24607,25,9,556,17,37,29,24603,21,20503,45,20495],[])]

set_option maxRecDepth 9999 in
private def da_12_4 : Ds := [
(0x2849492cc0311c0d6,[0xd223856a41400],[20527,20483,556,896,1040,796,17,45,33,160,1,408,25,41,13,9,21,548,284,1284,684,808,288,29,1304,652,1152,12,5,1168,1032,1412,37,640,168,36,1428,404,904],[0x52a5b0a220d0601c1300005c,0x58b52507300a4188130000a3,0x4e911943400ab61013a000a9,0xd270a8c02890462c146000ac,0x316a4a0e629062080226000c9,0xca7588c84a98400413a000cc,0x48a388ac4a06602c12c0011c,0x4aa5a12031d8410c13000123,0x4aa38c8032c4962012c00129,0x569008ec518682901620012c,0x30e41186a0a0ab02414800238,0x58932d045140718812c00283,0x58b4008a49c6231413a002c1,0x300a1212331d6121414800305,0x4085b065118893a813a00449,0x5664b00238d0a29012c00458,0x31625250730c0129014800486,0x4064a1655118710c12c00503,0x40620ce55244b62013000509,0xc244a0025b14731413a00512,0x4e62080c5a06a2a413000518,0x58a410cb49ca018816200603,0xd642818a0a04732414600612,0xc45230080a96749814600641,0x4ca415830088959c16200650,0x50b515832092638013000854,0x4475106b300a943012c008a2,0x46049c4653168214162008a4,0x467514484b08658012c008c4,0x1c814a0cb1b0a250022600912,0xd8b3984a4a0a408013a00914,0xcc75b0a02044942813a00922,0xd0139942281245b014600924,0x48b40d861140951c13a00a12,0x509301833896a21412c00a50,0x44431c695140b43013000a82,0x464300485b0ea49413000ac0,0x3102501650912638c14800c60]),
(0x3c3c147183e01c00,[0x4044094c1acc0,0x2220d6642980,0xd223856a41400,0x221910a5b0c0],[16411,16403,14,16395,6,2,9,20527,17,1196,25,21,20523,29,20515,672,33,28703,45],[]),
(0x13006690ac0678300,[0xc4b484ec51400,0x86b285403a580,0xc41480e451900],[16431,16423,940,1060,160,2,5,37,1308,21,13,424,20499,10,428,24603],[0x148c5a9283986208022800260,0x158b229283986208022a00890,0x1589399682286208022a00d00]),
(0x2a0066f0ac0678300,[0x2c251880722580,0xd223856a41400,0x2c45080643a580],[16431,16407,16399,10,16391,2,13,5,24619,21,556,17,29,20519,1444,25,912,41,24611,45,37,664],[]),
(0x39be13c031e60000,[0x14861850c38800,0xc4c2916152000,0xd223856a41400],[16407,18,16399,10,16391,2,21,13,24623,5,768,24619,428,1048,25,24615,256,24607,41],[0x1d2c32d0a2906208022a00540]),
(0x981501f48a039c00,[0x8034116c3a820,0x2a3ac8240d80,0x1d0b2994402460,0x23510e25a180,0x8206206a59c80,0x44060d0751160,0x40819d4222d80,0x44b4006c39140],[16431,16427,16419,812,928,45,412,13,29,1192,9,272,536,6,296],[]),
(0xa807ef0a01e78000,[0xc485848961400,0x44540d6062480,0xc41480e451900],[16431,16419,940,416,10,6,2,13,28715,512,20519,29,28699,25,21,17],[]),
(0x1501501f78a039c00,[0x5634088762800,0x4444006c59d40,0xc41480e451900,0x803504eb62080],[16431,16427,16403,16399,1192,41,268,6,9,2,17,20515,25,13,780,45,20511,21],[]),
(0xb007ef8980e38000,[0xc85104e032d80,0x82b2812362080,0xd223856a41400,0x45591034b020],[16431,16407,1324,276,6,2,9,512,14,17,1064,24615,780,536,24607,45,29],[]),
(0xa807ef0ac0678000,[0xc2b214074b040,0xc4c2156149c00,0xd223856a41400],[16431,16407,16403,1324,148,2,5,17,400,10,13,936,640,29,1024,33,20519,21,420],[]),
(0x1501601f7c9818c00,[0x864584cc2a800,0xc41480e451900,0xc44504c02b160],[16431,16427,16403,1192,144,2,5,41,384,13,10,24611,17,784,25,404,24607,21,45],[]),
(0x1902a0540f7940cc0,[0x40a12cec49860,0xc41480e451900],[16431,16427,16399,16395,16391,2,5,13,20519,37,17,556,45,21,28707,25,20511,9,41,20507,29],[]),
(0x1501581f7ca018c00,[0xc44004ab31d80,0xc41480e451900],[16431,16403,16399,10,16391,2,13,5,20523,41,904,25,37,812,29,21,28711,45,24611,33,17,1440,532],[]),
(0xb007ee78730c0000,[0x2520cec32c40,0x25610e232c60,0xd223856a41400],[16431,16407,1324,532,14,17,268,6,9,2,28711,45,21,916,512,24611,280],[]),
(0xb807efc8c0618000,[0x10a3004cc3a040,0xd223856a41400],[16407,18,16399,10,16391,2,21,5,20527,1040,33,136,28715,13,28711,640,668,20511,25,408],[]),
(0x3fbc1e01f3e00000,[0x880199414b0a0,0x10232994248180,0xd223856a41400],[16411,22,16403,14,10,6,2,38,20523,17,916,32815,30,33,32803],[]),
(0x2a007ef0b01e78000,[0x82b40ca923000,0x8092ac2c41060,0xc412812442d80,0xd223856a41400],[16431,16407,18,16399,10,6,2,13,20519,32811,20515,940,29,45],[]),
(0x3fbe1f00f1e00000,[0xc20315424b080,0x1885189013b000,0xd223856a41400],[16411,22,18,16399,10,6,2,38,25,24619,13,32815,28707,30,33],[]),
(0x3fb317807ce00000,[0x4022194349580,0x440299434b080,0xd223856a41400],[16411,22,16403,14,16395,6,2,9,17,20523,908,32815,41,24615,37,24611,33,25,808],[]),
(0x1a05401f38b039c00,[0x80120cec42d40,0x240509c6222d00,0x82b028e362080,0x2220d0a3b160],[16431,16427,16403,14,16395,6,2,9,17,20515,25,652,33,21,32807,45],[]),
(0x2a007ef8b80e38000,[0x10a3088c03b160,0x4022152c42c60,0x1483608e132c00,0xd223856a41400],[16431,16407,18,14,16395,6,2,21,24615,784,32811,9,24611,29,24607,37],[]),
(0x3fb311f60ce00000,[0x4861006a620a0,0x8045186c41420,0xd223856a41400],[16411,22,16403,14,16395,6,2,9,20523,33,908,32815,41,28711,20515,37,29,296],[]),
(0x34007e43b319e0000,[0x1481188eb02580,0x14614916700980,0xd223856a41400],[16431,16407,18,16399,10,2,16391,21,45,37,20519,33,25,768,13,5,29,32811,24611,20511,684],[]),
(0x3000ff807ffe00000,[0x1489188c162c00,0x14060888362560,0xd223856a41400],[12335,16423,1068,30,16411,22,25,18,14,16395,36907,12,128],[]),
(0x26007effff0000000,[0x106b308a161c00,0xc475918131400,0xd223856a41400],[16431,16415,26,1304,684,18,14,10,6,2,36903,36899],[]),
(0x2306001fc070f9c00,[0x435056441d80,0x82042d4438d80,0xcab4904839820],[16431,16427,1196,552,14,17,932,41,652,45,284,29,6,9,288,33,16419,32795,556],[]),
(0x98461800fc0fbc00,[0xc493816162880,0xc2a480eb61040,0x245092762c60,0xc41480e451900],[16431,16427,16423,1064,420,10,6,13,2,544,16415,804,45],[]),
(0x15013118c00f83dc0,[0x96050469620c0,0x80a42ccc48c20,0xd223856a41400],[16431,16427,16419,16411,672,33,408,13,9,268,6,25,20519,556,36,17,28703,45,41],[]),
(0x98479800fc0f8c00,[0x40b208e353120,0x2748d6253080,0xc41480e451900],[16431,16423,16415,804,540,37,144,2,5,17,428,28707,29,256,45,24619,13,21,168],[]),
(0x2306003fc07ef8000,[0x106b5090161400,0x106a588a162000,0xc255888053100,0xcab4904839820,0x102060d4259500],[16431,16427,16419,936,672,41,788,1,556,14,45,10,32807,168],[]),
(0x2604604f7f7e00000,[0x83088aa62cc0,0xc465918151400,0xc465942053080,0xcab4904839820],[16431,16411,1068,664,18,21,1312,25,1168,424,45,10,32799,13,16391],[]),
(0x260470477f7e00000,[0x106b308a14b000,0x146b1008c49820,0x8265958051060,0xd223856a41400],[16431,16411,1068,664,18,14,21,6,2,16395,24619,9,24615,32799,41],[]),
(0x27003effff0000000,[0x4472006662ca0,0x1067588c12b000,0xd223856a41400],[16415,26,22,16403,14,10,6,2,20527,17,28715,36903,34],[]),
(0x27801effff0000000,[0xc223980c590a0,0xd223856a41400],[16415,26,22,18,16399,10,6,2,24623,29,1300,36903,34,41],[]),
(0x7ffc01f1f0000000,[0xc816180551c40,0xd223856a41400],[12319,26,22,16403,14,10,6,2,29,24619,1172,36911,37,28707],[])]

set_option maxRecDepth 9999 in
private def da_12_5 : Ds := [
(0x19ff8000007ff8000,[0xc816200552440,0xc41480e451900],[12327,34,16407,18,14,10,6,2,37,20523,29,928,26,21],[])]

set_option maxRecDepth 9999 in
private def da_13_0 : Ds := [
(0x1fc3f8fe7f7ffe00000,[0x4405a8a3498e0],[46,42,38,34,30,22,18,14,10,6,2,28699,25,32819,49],[0x6b16a4a0e6290620800000007f,0x6a9283998520c4102c00200081,0x6a50731584188205a800400083,0x6906208188398ab52400600087,0x61062081ab525073140060008f,0x62507315ab510620800040009f,0x6a50732d4520c4103000800181,0x6a0e62b1641882052400a00183,0x69cc5231631040a4a000c00187,0x69cc52316a4a06208000e0018f,0x6ad4941cc520c4103001000381,0x6a928398a41882062c01200383,0x6b16a4a0e31040629001400387,0x62d4941cc520c4103400800781,0x6b168398a41882052401600783,0x5b14941cc520c4103400200f81,0x3b58b525062906208001801f80]),
(0x30000ffc01f1f3effc00,[0x4405a8a3498e0],[12339,34,30,26,22,28711,1200,1324,28719,2,6,10,14,37,17,28691,49,45,41],[0x5a9ac4a0e62906208001a00c00,0x5b54c20c41025073140040101f,0x6b16a398a448c4102001c01021,0x6b16a18820498a441c01e01023,0x6b16a188204a0e629002001027,0x6b16a398a44a0620800220102f,0x6b14b3148838c4102401e01061,0x6b16a290694082039802401063,0x6b16a2906941cc208002601067,0x6b14b41cc520c41024020010e1,0x6b14b39841014834a0026010e3,0x6b14b40c4101cc5224022011e1,0x5b58a4a0e629062080004013e0]),
(0x3800f003e1f1f3effc00,[0x4405a8a3498e0],[16435,24623,1072,30,26,22,38,14,10,6,2,33,556,17,1444,41,49,45,28715,1556],[0x6b16a498a440c4101c02800221,0x4b14b69cc520c4102002200a01,0x525ac5a0e62906208001600e00,0x63528398a450c4102c01e01021,0x6b169414835082039802a01023,0x6b1694148351cc208002c01027,0x6b16941cc520c4102802e01061,0x6b16a4a0e62882020c03001063,0x6b1683a8c520c41024032010e1,0x5352c5a0e62906208000a011e0]),
(0x23838003e1f1f3effc00,[0x4405a8a3498e0],[20531,20527,1328,38,34,26,22,14,10,6,2,556,41,49,29,45,17,1568,1428,28703],[0x6b167328a448c4102003400121,0x6b1683a8c54882020c03600123,0x6b1673292520c4102003800161,0x621aa290e648c4102c03800321,0x625a62910750c4102c02000821,0x629a2080e6594834a002c00823,0x625a62914838c4102c03200861,0x62da73154941062080012008e0,0x635283a8c520c4102c02001101,0x6354732c41014834a002c01103,0x6352a41cc520c4102c03201301,0x6356a4a0e62906208001201700]),
(0x3c000781ef0f01e7bfc0,[0x4405a8a3498e0],[20531,24623,42,1192,34,26,22,18,10,6,2,944,45,37,13,49,1440,29,28687,1552,1536],[0x6b0e65a8a41a44102003a00111,0x634835244102d0731403600113,0x6b1075a8c520c4102403c00131,0x6b16a39841020a41a403a00411,0x6b16a41c41024c520c03c00413,0x6354920d073144102c03600431,0x6b16a4a0a419c4101803e00511,0x4b16d41c62080c522803200701,0x4b1075b4c52286208003200d10,0x6b16a4a0e62906208004000f00,0x5352862c62080e629000c0100f,0x63528398a41ac4102802401011,0x634833144102d0752403001013,0x6b128398a41ad4208004201017,0x634c520d075244102c03001031,0x6b16a4a0e62906208004401033,0x6b0e64a142080a41ac04201071,0x5358b4a0e62906208000c010f0]),
(0x31c1c07000f0f1e7bfc0,[0x4405a8a3498e0],[20527,42,24627,808,22,18,2,6,10,25,34,30,45,432,1296,13,49,1564,28711,37],[0x6b107315641a84102404600091,0x6b128399652286208004800093,0x6b1073156a20c4102404a000b1,0x4b107598a41a84103404a00191,0x6b16a3992520c4102004c00481,0x6b16a41d22080c520c04e00483,0x6b16a315241a04101c05000491,0x6b16a49cc520c4102005200581,0x5b0e6290694344102804200c11,0x5b4c5104041b14941c03000c13,0x6b1282906b3984102805400c31,0x6b16a4a0e62906208005600c70,0x6352839942080a41ac02601081,0x6b14941d62080c520c05801083,0x6b12859cc520c4102805a01181,0x334a462d4941c6208001401380]),
(0x303d80600f0f01e7bfc0,[0x4405a8a3498e0],[16431,42,24591,10,6,2,34,26,22,18,13,28703,29,424,1568,1408,45,28711,49,37],[0x6b0e65a8a41a44102005c00111,0x6b16a4a0c521c6208005e00510,0x5a9ac4a0e62906208004000c0f,0x6b128398a41ac4102806000c11,0x6b14941c4102cc520c06200c13,0x5b14941c833144103405800c31,0x6b1075a8c52246208006401110,0x5352862ce62906208006601300]),
(0x71c1f87e3f3871c0000,[0x4405a8a3498e0,0x82d1810539880,0x20ed0196252420,0x190059c490b540,0x823400a7234c0,0x4668488194e0,0x1d096982b00940],[20515,30,26,20491,6,2,42,38,18,14,33,28719,9,280,21,28695,49,1024,45],[0x6b16a4a0e629062080068001c7,0x6b0e65948a1892102006a00249,0x1b58b508204a0e629006c01038,0x6b128594833994208006e01208,0x6b1285948351cc208007001218,0x6b147308204a16520c07001608,0x1b528398a462d4208006c01e00]),
(0x187ff0000001f3effc00,[0x4405a8a3498e0],[12331,38,24595,14,10,6,2,30,26,22,1060,33,28719,17,1456,49,45,41],[0x6b168398a450c4102407200621,0x6b169414835082039807400623,0x6b16941cc520c4102807600661,0x5b58a4a0e62906208007801800]),
(0x26030011f700fe07bfc0,[0x204b324a3610e0],[16435,16431,24615,812,22,18,10,6,2,25,24591,13,49,816,45,928,428,28707,41,37,1552,1536],[0x5a9a7431262906208005e00380,0x6b16a4a0e62906208007a00580,0x5b54c49d062906208005e00680,0x6ad883a9262906208007a00700,0x6b16a4a0e41984101407c00811,0x41daa4b1662906208007200980,0x6ad883a9241984101407c01011,0x434ec5a9262906208007201600,0x5b588398a41a84102407c01811,0x6b16a4a0e52186208007e01813,0x6b16a4a0e620c4101408001831,0x6b16a4a0e62906208008201870]),
(0x27030018f380771c1df8,[0x4405a8a3498e0],[16431,20531,24615,684,18,14,26,6,2,300,9,21,1316,45,928,49,29,1048,33,1420,1408,768,1328,1536],[0x6b16a4a0e62906208008400540,0x6b16a4a0e62906208008600640,0x6b16a4a0e62906208008800700,0x6b16a4a0a4188e101808a00809,0x6b16a4a0a4188e608008c0080b,0x6b16a4a0a438c4101808e00819,0x6b16a4a0e6188a101009000849,0x6b16a4a0e620ca208009200948,0x4a1ab530e629062080060009c0,0x6356a498202910311c07e01009,0x4b50c5a8e62906208007401600,0x531a84ace61040520c03a01807,0x5b1a7320a41894102408a01809,0x6b16a4a0a4188e60800940180b,0x6b16a4a0a438c4101809601819,0x6b16a4a0e62906208009801838]),
(0x241f0018f38c071c1df8,[0x4405a8a3498e0],[16431,20515,24627,944,26,18,14,6,2,684,1192,9,21,1312,49,29,33,1560,37,24587,1420,1024,45],[0x6b16a4a0c51040419c09a00501,0x6b16a4a0c51040419c09c00601,0x5a1aa4b0e62906208008800700,0x6b16a4a0e620ca208009e00848,0x6b16a4a0e6188a10100a000849,0x6b16a4a0e6290620800a200858,0x6b16a4a0c520ce20800a4008c8,0x3996a6b1281040520c04200907,0x6b16a4a0a4188e10180a600909,0x6b16a4a0a4188e60800a80090b,0x6b16a4a0a438c410180aa00919,0x4b58b428e6290620800ac00938,0x6b16a4a0e620ca20800ae01048,0x4b50c5a8e6290620800b001600,0x5b1a5320e920d4208009e01848,0x531a84ace61040520c04c018c0]),
(0x24c30021ef0c01e7bfc0,[0x4405a8a3498e0],[16431,20531,20515,944,26,18,672,33,10,6,2,21,428,13,29,1316,49,24615,45,41,1408,1560,1040],[0x6b16a4a0a4398620800b200310,0x6b16a4a0a4398620800b400610,0x6b16a4a0e6290620800b600700,0x6b16a4a0e620c410140b800841,0x6356a498e81882029008e00843,0x6b16a4a0e62904100c0ba00851,0x6b16a4a0c520c4101c0bc008c1,0x6356a498832a04101c09200911,0x4a1ac5a8e6290620800be00930,0x6356a494c820c4101c08001041,0x4b50c5a8e62906208007601600,0x5b1a62a0ea20c410240b801841,0x6b16a4a0e6290620800c0018c0]),
(0x21e30003fe01f3e39c00,[0x1163104c92b400,0x106b488c12b400,0x4405a8a3498e0],[16431,20499,14,24627,780,22,30,17,6,2,300,25,1316,1200,33,9,28707,1564],[0x6356a48c47404052180a800839,0x525ac5a0e6290620800c200878,0x6b16a4a0e3118a10100c400889]),
(0x23c30011f708f007bfc0,[0x4405a8a3498e0],[16431,16415,24627,1072,1180,1316,45,428,10,6,2,22,18,13,25,41,49,28699,37,912,29,1568,1408],[0x5a1a649d85228620800b200290,0x6b16a4a0e5218620800c600610,0x5216c49da62906208005e00680,0x59988395a41a84102409200891,0x6356a49cc3120a40800aa00893,0x6b16a4a0e620c410140c8008b1,0x41dac5a926290620800ca008f0,0x599883a9a520c4102408400901,0x6b16a4a0e520c410180cc01101,0x4358b524e6290620800ce01500,0x428ec5a5a62906208006401600,0x61d6a4a1a62906208007a01900]),
(0x38000fbc1e01f3effc00,[0x4405a8a3498e0],[16435,24619,38,1444,560,14,10,6,2,30,26,22,17,33,41,32803,49,45,1536],[0x62d49698a440c4101c08200221,0x6b16a49cc5410620800d000a20,0x62daa4a0e6290620800d200e00,0x6b168398a450c410240d401021,0x6b16941483508203980d601023,0x6b1694148351cc20800ac01027,0x6b16941cc520c410280d801061,0x6b16a4a0e62882020c0da01063,0x6b1683a8c520c410240dc010e1,0x5b58a4a0e6290620800de011e0]),
(0x7038008eb8380fc1df8,[0x4405a8a3498e0],[16435,16431,24619,812,920,1200,49,18,14,6,2,9,304,45,29,33,41,21,28695,1316,1312,37,25],[0x6b16a4a0e6188a10100e000109,0x399a94298b2906208005c001c0,0x6b16a4a0e620ca20800e200248,0x3b56a4b106290620800cc00580,0x3b4cc5a9282906208005c00700,0x5b5883994929062080086008c0,0x5b1aa499072906208008601600,0x5358b4a0e62906208003e01807,0x5b588398a41894102409001809,0x6b16a4a0e6188a40800e40180b,0x6b16a4a0e628c410100e601819,0x3b58b51928290620800e801838]),
(0x2862c00f1e0070e39df8,[0x4405a8a3498e0],[20531,20527,24619,812,22,30,14,2,6,25,548,1192,45,49,17,33,304,9,1308,1164,41,37,1556,24611,1428,1536,1408],[0x6b16a4a0e3118a10100ea00089,0x6b16a4a0e3118a40800ec0008b,0x6b16a4a0e6290610080ee000a9,0x6b16a4a0e3118a10100f000289,0x5a9a762124198a208005000298,0x6ad89518a3120e10100f000489,0x5b54c398a41a12208005000588,0x6b16a498a41a0e20800f200608,0x32d8851481025a311c08e00609,0x6b16a4a0e6290620800f400618,0x6ad89520e4198a20800f200680,0x3316a425a10148311c08e00681,0x6b16a4a0e4198a20800f600688,0x6ad89510662a0e20800f400780,0x5b1a7404064948312809400821,0x6b16a4948838c460800f800823,0x62da5504043250311c0e400829,0x6b16a49cc520c410200fa00861,0x32d8850405225a311c0aa00a09,0x525ab610662a0e208006200a18,0x5b588394864840312809401021,0x6ad8950c48394860800f801023,0x6ad8950c4521cc10200fa01061,0x6356a2a5043040311c0e4010a1,0x3316a425a52040311c0aa01481,0x5352c5a0e62906208006201580,0x6b16a4a0e6290620800fc01807,0x5b588394864840312808c01821,0x6b16a4948838c460800fe01823,0x5358b4a0e62906208003c01860,0x5b58940c47314810280fa01861]),
(0x281e6020fc03871c1df8,[0x4405a8a3498e0],[20527,20519,24627,1072,26,18,14,6,2,292,9,936,29,49,1304,45,21,1152,41,37,1316,1440,684,1420],[0x6b16a4a0e6188a101010000049,0x6b16a4a0e6188a40801020004b,0x6b16a4a0e628c4101010400059,0x2b16a4a0c7189a101010200149,0x5a5a4618a7081431200f000249,0x6b16a4a0e6188a101010600449,0x6b16a4a0c51040419c108004c1,0x6b16a4a0c51040419c10a00601,0x6b16a4a0c51040720c10c00603,0x3ad8952062080c52340f800609,0x6b16a4a0e62906208010e00640,0x629a95a0e5104041980f600641,0x3316a41d2d20ca20800a200648,0x6b16a4a0e629062080110006c0,0x6b16a4a0c520ce208011200908,0x6b16a4a0a4188e101811400909,0x6b16a4a0c53906208011600918,0x3998b6a9282906208005400a07,0x5a1a761820189452240a800a09,0x6b16a4a0a4188e608011800a0b,0x4b50c398a450c4102c0a800a19,0x4358b524e62906208011a00a38,0x6b16a4a0c520ce208011c01108,0x6b16a4a0c53906208011e01118,0x6b16a4a0e620ca208012001148,0x4b1aa42ce61040520c05a011c0,0x2a8e85a58d20cc20800c801448,0x4b50c5a8e629062080122014c0,0x531a85a4e61040520c05201900,0x5b1a7424c520d420800a401908]),
(0x2862c040e6078f039df8,[0x4405a8a3498e0],[20531,20527,20519,816,22,30,2,6,14,1060,9,25,49,300,1308,45,41,1408,1556,37,1164,17,33,28691],[0x6b16a4a0e629061008124000a9,0x6b16a4a0e4198a208012600288,0x42da5490c31298101c0a000289,0x6b16a4a0e62906208012800298,0x42da7498a41a9820800a400388,0x6b16a4a0e4198a208012a00488,0x4356a3a584198a20800bc00498,0x1b16a425a6390a20800ba004a8,0x5a12c698a419d4208011e00588,0x6b16a4a0e62906208012c00618,0x5990c69d24195420800a200688,0x5b54c4a0e62906208004e00780,0x6b16a4948838c4101812e00821,0x6356a39486484081880f800823,0x6b16a48c48398a101013000829,0x6b16a49cc520c4102013200861,0x599886840311d452240aa00a09,0x525ac5a0e62906208013400a18,0x5b5883148750c4102409601021,0x6356a39486484081880fe01023,0x6b16a49cc520c4102013601061,0x6356a2250538c410180e6010a1,0x2358b1a928398a20800da01460,0x3b56a2a586410620800c8014a0,0x52d2c6a0e4198a208005801580,0x5b5883148750c4102408e01821,0x6256a6a0e4198a208012c01860]),
(0x20cf8001ef0f01e7b300,[0x40d10ca922d00,0x40b48c8d2a040,0x4405a8a3498e0,0x5a010c882ad20],[20527,20487,2,24627,34,26,944,18,10,5,640,21,41,1416,428,1312,45,144,37,49,29,1152,13,1560,1192,1432],[0x4ada7320625302029011400113,0x6b16a4a0e61882029013800141,0x6b16a4a0e6080a418813a00145,0x6b16a4a0e62906208013c00154,0x4316a398a4188204b413600431,0x6b16a4a0e61882029013e00541,0x6b16a398a4188204a014000701,0x6b16a398a44a06208014200710,0x5b58a4a0e6290620800440080f,0x6356a290623a50608011800817,0x5a9ac4a0e62906208014400833,0x6b16a18928080e629014600845,0x6b16a39928290620801480084c,0x6b16a18928398a408014a00854,0x6b16a399282906208014c0104c,0x6b16a4a0e6188a408014e01144,0x5b54c4a0e62906208015001700,0x531ab080e6290624a00480180c]),
(0x3c00079e0f0f01e7bfc0,[0x4405a8a3498e0],[20531,24623,432,10,6,2,38,34,26,22,18,13,940,49,1440,1536,29,45,24619,41],[0x5b107334a41a84102409800111,0x62d483b441024c520c0fc00113,0x4ad483b0833144103412c00131,0x6b16a398a41a4410200e800311,0x4b1683b4c5228620800dc00910,0x53169434a4398620800d800930,0x4b58b41cc5228620800ca00b10,0x62daa4a0e62906208000e00f00,0x6356a4a0e62906208000c0100f,0x6b168398a41a84102415201011,0x63542080a41ace64a00ac01013,0x6b168398a41a92208011a01017,0x6b16520d283984102815401031,0x5b1a2080833150752413401033,0x4ad820814520d0733415201071,0x5b58a4a0e629062080156010f0]),
(0xe028c4c00707f039df8,[0x4405a8a3498e0],[16435,20527,20523,1196,932,816,22,41,49,14,6,2,17,28683,25,45,9,29,37,552,33,928,1428,1292],[0x6b16a4a0e628c4101015800121,0x6b14b424e3118a101015800209,0x41dac5a9262906208015a00380,0x5b50c3a544198a208009c00580,0x5b58849d462906208009c00a80,0x62da241d46214610240ee01029,0x5b50c218a101d231280a001409,0x5356c424e4198a208005001418,0x5b588310a7484031280a001821,0x5358b4a0e62906208005001860])]

set_option maxRecDepth 9999 in
private def da_13_1 : Ds := [
(0xc0e985800c0c1e7bfc0,[0x25a83982402ca0,0x21a9290060a8e0,0x4405a8a3498e0],[20531,20527,20523,1196,26,18,10,2,164,41,33,5,1024,29,49,21,940,37,45,24599,160,1432,1296,13,28687,1544,1580,1576,676,928],[0x6b16a4a0e62906208015c00055,0x6b16a4a0e6188a408015e00144,0x6b16a4a0e6080a418816000145,0x6b16a4a0e62906208016200154,0x6b16a4a0a4188e6080164001c4,0x6b14b42462398a408015e00214,0x6b14b42420398a418816000215,0x531a64a062290eb08016400234,0x1316a4a0c72146d08016200254,0x4a1ac5a8e62906208016600303,0x4acad31c202206253010200311,0x4ada5398880806253010200341,0x4b56a11c204308619412400415,0x4b56a430203986229013600503,0x5b52c2182041c622a810600511,0x5b52c2182041caa18810400514,0x4b50c52ca43986208004800530,0x4b54b3890c0808619412400845,0x4b54b620e60806229013600a03,0x5b58931107080622a810600a41,0x5b58931107080aa18810400a44,0x4b5885a8e62906208004800ac0,0x5b1a6188a9220ea08013a01054,0x5b1aa4a020398a418814001430,0x5b14d424e6080a4188140018c0]),
(0xa628c4c00787c039df8,[0x4405a8a3498e0],[20531,20527,20523,1196,22,14,6,2,812,25,17,540,932,41,49,29,1556,33,1292,9,45,28683,1568,1428,908,940,1576],[0x6b16a4a0e62906100816800029,0x6356a31447491030801620002b,0x6b16a4a0e628c4101016a00039,0x6a8ec4a163118a101016a00069,0x6b16a4a0e62906100816c00129,0x6ad87425462906100816c00229,0x5a4ad31181020e312810200289,0x41d2d5a984198a208004a00298,0x6b16a4a0e520c4101816e00301,0x6196a4a1a520c4708016400303,0x51c8d2a583120c102c16a00309,0x535872a48830c4102c16a00321,0x2316a324e1021a31140e600489,0x5b52c3a144198a208010800498,0x5952c219a1020e312810200509,0x424ec52da4198a208004a00518,0x5b589310a83840312810200a21,0x435875a9262906208004a00a60,0x6b16a4a0e62906208017000a80,0x3b14b6a12520c410180fe00a81,0x5b1a5219283840312810201121,0x431a952ce62906208004a01160,0x6ad87425462906208017001500,0x3a9894356520c410180fe01501,0x228ec32568684031140e601821,0x5b14d3a1262906208010801860]),
(0x703801604f0f1f83fc0,[0x4405a8a3498e0],[16435,16431,20523,940,796,1200,49,18,688,41,25,45,10,6,21,2,24591,33,13,29,37,1040,812,1312],[0x6b16a4a0e62904100c17200111,0x399ac5a92829062080174001c0,0x6b16a4a0e620c4101417600281,0x5b4ec428c9290620800c600540,0x3b4c84a96c2906208017400700,0x5b58839949290620800b4008c0,0x5b1a9518e8290620800b401600,0x5b588290c33a8410240ba01811,0x6b16a4a0e62906208017801830]),
(0x3381806001f1f3effc00,[0x4405a8a3498e0],[16431,42,24627,936,26,22,34,14,10,6,2,29,24595,17,45,37,1568,49,32807,1428],[0x6a0e64a8a458c4103017400121,0x59dac428c520c4102407a00501,0x6a928290e660c4102c0be00c21,0x6ad4920cc56082041c13400c23,0x6b1283996520c4102817a00c61,0x6b16a4a0e62906208017c00ce0,0x635074acc520c410280ce01101,0x5352862ce62906208017e01300]),
(0x24c2604610fc01e7bfc0,[0x40a5a0c361040],[20531,20527,20523,1196,26,18,10,6,2,24591,29,13,21,1064,672,45,1304,49,1040,41,33,1572,28703,37,1200,1536,1408],[0x6b16a4a0e62904100c18000051,0x6b16a4a0e62904100c18200151,0x535864ad072906208017800170,0x1b16a4a0c72144103418000251,0x6ad884a8a43984100c18200451,0x531ab498a441c62080178004d0,0x6b16a4a0a43986208018400510,0x42da62a4835304101c0a200511,0x6b16a4a0e62906208018600530,0x6ad884a8e62906208018400540,0x435692994c20c4101c0a200541,0x6b16a4a0e62906208018800550,0x6ad884a8a439862080186005c0,0x59da533083428410240c800911,0x4a1aa5b0a43986208017a00930,0x6b16a4a0c520c4101c18a00a01,0x5b589520622902039813600a03,0x6b16a4a0833984101418c00a11,0x4b5885a8e62906208018e00a30,0x6ad884a8833144101c18a01201,0x5b1a8524a41882039813601203,0x6ad884a8e620c4101418c01241,0x4b1aa5a0a43986208018e012c0,0x5b4ec3150a20c410240c801441,0x4b50c5a8e62906208017a014c0,0x6b16a4a0e62906208019001a00,0x5b58851c83314410240bc01a01]),
(0x3c00701c01f1f3effc00,[0x4405a8a3498e0],[20531,20527,42,1192,34,26,22,45,944,14,10,6,2,37,29,560,49,17,1440,1556,1536],[0x6b0e65a8a448c4102019200121,0x6b1075a8c54882020c19400123,0x430e652d2520c4103419200161,0x5b10d290e650c410240c000421,0x5a5ac314835082041c12c00423,0x62d4d3992520c4102019000461,0x62d4d4a0a438c4101817800521,0x6b16a41cc54906208019600720,0x6a507530c520c4102c0ca00d01,0x5a9ac4a0e62906208017c00f00,0x6b128398a458c4102819801021,0x6348331507588205240da01023,0x6b1283996520c4102818e01061,0x5352862ce62906208019a010e0]),
(0xe03302301807f039df8,[0x4405a8a3498e0,0x29a9104c72b000],[16435,20527,20523,1068,304,6,2,22,25,14,9,808,41,45,1172,49,37,33,816,28691,29,17,1060,24607],[0x6b16a4a0e3118a101019c00209,0x41dac5a9262906208019e00380,0x6b16a4a0e4198a20801a000488,0x62da23a9051988102412401029,0x62da53a901011231180ec01409,0x62da53a904484031180f001421,0x62da93a904198a208012801460,0x5b58629c83121410240c401809,0x4358b3a926290620801a201818]),
(0xa63302310087c039df8,[0x4405a8a3498e0],[16423,20531,1456,804,22,14,548,6,2,17,9,25,304,37,49,41,29,292,45,1300,908,1556,1420],[0x6b16a4a0e6290610081a400229,0x4ada4314e31298102010400289,0x41dac5a926290620801a600298,0x6b16a4a0e6290620801a800580,0x4b5673148a60c4102010400621,0x434e95a984198a20801a600660,0x4358b3a926290620801aa01900]),
(0xe033010e076730c61f8,[0x4405a8a3498e0,0x14cd009474b020,0x18a069d4162440,0x18ad0892c51c00,0x18a06b1213a840],[16435,20527,20511,1328,808,22,14,25,560,45,29,6,2,17,41,1172,37,24587,33,816,9,49,932],[0x41dac5a926290620801ac00380,0x5b1a5191223994102012401029,0x2358b52468398a208019401418,0x435673106a6152208018201428,0x4a16c51da62906208011e01460]),
(0xc0f6001e0ccc6183fc0,[0x1ccd10d414b000,0x40d31d035a440,0x18e26854362400,0x2d11d035a4c0,0x1ccd0054362440,0x4405a8a3498e0],[20531,20527,20519,932,26,18,2,10,164,29,49,45,5,1304,37,21,1024,41,33,944,172,28695,13,1560,1408,24591,1544,676],[0x5b1a2004c41a8e54a015c00055,0x6b16a4a020398a41881ae00215,0x6b16a4a0e6290201881b000251,0x62da64a8823a0a30801ae00254,0x4a1ac5a8e6290620801b200303,0x6b16a4a0e6290620801b40050c,0x4b50a5b020290623981b2006c0,0x5b585218203a86912013c00815,0x5b589428202906239814200903,0x5b1a6214483a86908013c01054,0x5b1aa424e629062080142014c0,0x4b58b428e6290620801b60180c]),
(0xb83c004e0758303e1f8,[0x14ed0092b32020,0x20ed0092c51420,0x4405a8a3498e0],[20531,20527,20515,812,14,6,2,24587,33,41,920,25,29,1308,37,684,21,45,1172,49,17,9,1060,1576,676,1568,796,28691,1328,1072,284,1548,1420,1536,1408,896],[0x6b16a4a0e6290610081b800089,0x5b58312504315470801600008b,0x635662a9231208101c1a4000c9,0x4ada5510cc38c41020106000e1,0x53583125043156101c16000129,0x6b16a4a0e6290610081ba00209,0x5b1a64904819d450801ae0020b,0x6356a49cc41150100c1b000229,0x531a620d0559d2208018200268,0x6b16a4a0e6290610081bc00289,0x315ac5a928390620801be002e0,0x62da4488ca3950100c1b000309,0x6b16a4a0e6290620801c000328,0x4ada5620ca39062080120003a0,0x1316a4a0e628c810341ba00449,0x62da3289265208101c1a400489,0x6b16a4a0e628c410101c2004c1,0x4b56c51cc520c4102010600581,0x53587321692906208018c006c0,0x5358522d0619d2208018200708,0x334a859d2c510620801be00780,0x6b16a4a0e6290610081c401809,0x3358b524a8390620801c601818]),
(0x1e03c001e0f70e07bfc0,[0x4405a8a3498e0],[20531,46,24579,38,28715,30,22,18,10,6,2,24591,13,25,1060,49,41,33,812,1308,428,1536,24611,1552],[0x6a0e62b1641a8410241c800091,0x6a50102d43130e629016600093,0x6a0e41a56a314410301a6000b1,0x6a0ec598a41a8410241ca00211,0x6a50a58405230623981b200213,0x4a0eb618aa20c410341ca00231,0x698a859d241b0410281be00291,0x5a50c69cc520c4102812200381,0x52507331a522c6208017a00690,0x4a0ed62d46290620801cc00780,0x531a5221673246208018600890,0x5b5841a4e62a84102012800891,0x5b5852214939862080186008b0,0x4adaa61cc520c4102011000a01,0x5b58951062080c541c0f400a03,0x42d2c518a419c4103411e00a11,0x6b16a4a0e6290620801ce00a80,0x4adaa618e520c4102010e00a81,0x531a63a1652246208018400a90,0x6a926290683b04102c0c201811,0x6ad4520407330624a014401813,0x6a928398ac20c4102c1d001831,0x4b58b520e6290620801d201870]),
(0x2860f04cf80070ec61f8,[0x18ac489013b400,0x1985105093b400,0x4405a8a3498e0],[20531,20519,1328,804,22,30,14,6,2,33,24587,25,1044,17,1448,49,37,9,41,28691,300,45,1172,1164,1408],[0x2b1694106a698e208018c001a8,0x6b16a498a41a0e20801d400268,0x4b5674298629062080116002e0,0x5358b4a0e6290620801d601580]),
(0x3e000781e7070e07bfc0,[0x25071896153400,0x4405a8a3498e0],[20519,34,30,24627,1436,42,22,18,37,10,6,2,432,45,32795,13,25,49,1552,1536],[0x6b0c55a0e41a8410241a200191,0x5b54c1040520d0732411a00781,0x530e64a1a522c6208018e00c90,0x6b16a4a0e6290620801d200f80]),
(0x1c00e181ef0301863fc0,[0x102540cea58040,0x40d10ce933100,0x4026a0c361d20,0x5a0188c93b100],[16435,20515,1456,928,26,18,28695,10,29,13,152,2,5,45,432,49,24619,37,33,41,21,944,896],[0x6b16a4a062398a40801d800114,0x6b16a4a062398202901da00211,0x4a1ac5a8e6290620801dc00700,0x6b16a4a020398a41881de01015,0x5358b4a0a43986208006a0180c]),
(0x180ce1a18f0301863fc0,[0x2853466124e0,0x21a110ce933000,0x102540cea58040,0x1daa61824020a0,0x4086a4e332840,0x2d1214939860],[20531,20523,1072,1448,26,928,18,10,2,5,152,29,13,45,41,49,33,28695,37,944,384,21,1544,896,1560,1280],[0x6b16a4a020398a41881e000015,0x6b16a4a062398a40801e200017,0x6b16a4a062398202901e40001d,0x6b16a4a0e6290620801e600055,0x6b16a4a020398a41881e800115,0x3316a4a0203b48510c1e800215,0x6b16a4a0a4398620801ea00310,0x3316a4a0623b4202141e400311,0x3316a4a0623b4850801e200314,0x6b16a4a0e6290620801ec00330,0x4a1ac5a8e6290620801ee00603,0x6b16a4a062398202901f000611,0x3b1a65a820188a44a01b60110c,0x6b16a4a062398a40801f201114,0x6b16a4a0e6188a40801f401144]),
(0xcc0e1e1ec0001863fc0,[0x4405a8a3498e0,0x21a9080a321c40],[16419,20531,1456,928,26,18,672,10,29,5,2,152,21,37,45,416,13,28715,49,33,1168,164],[0x6b16a4a0e6290620801f600154,0x6356749062328204141f000311,0x5356722062331250801f200314,0x4a1ac5a8e6290620801f800330,0x6a96962020188a43981ec0050c]),
(0xe0303930181fc0ffc00,[0x827601246a860,0x80c385446a460,0x4405a8a3498e0],[16435,20523,20519,1456,940,816,22,49,14,41,6,2,9,292,37,24595,33,17,1052,25],[]),
(0xf03219180c0f6183fc0,[0x4034998d128e0,0xc3504ec125a0,0x4c068d2c51c40,0x403499876a840,0x4405a8a3498e0,0x18075346810520,0x2668d474b040],[20531,20523,20519,932,18,10,2,20487,5,37,29,1052,800,33,41,25,688,1152,168,1168,1304,408,176,164,1436,1048,49,13,676,1552],[0x6b16a4a0e6290620801fa00054,0x63567310402a8694041e600055,0x53567310402b1230a01e600095,0x6356731048514690801f600154,0x3998a6aca9189040801f4001c4,0x6b16a4a0e6290620801fc00215,0x6b16a4a0e6290201881fe00291,0x399ac5a92829062080200003c0,0x6b16a4a0e62906208020200454,0x6b16a4a0e6188a408020400544,0x2b58452d283986208006a0088c,0x6b16a4a0e62906208020601403]),
(0xc63039308087c0ffc00,[0x447481846a860,0x4120d8951da0,0x4405a8a3498e0,0x40220d49634e0],[16423,20531,1456,292,6,2,22,9,812,1280,45,17,556,14,804,25,49,41,1036,24607],[]),
(0x181f03870383f7ff8000,[0x40258d4549880,0x10654818259820],[24627,46,38,24619,30,26,18,14,6,2,684,21,41,292,9,49,33,1068,1548,1280,1060,268,512,1560,1304],[0x6a5073148c1896102820800049,0x6a5073148c1896a08020a0004b,0x625073148d58c4102820a00059,0x625073148d58c4a0802080005b,0x6a507330a41896102820c000c9,0x6a507330a41896a08020e000cb,0x69cc9430a45040312c20e000d9,0x59ccd614834a1420800540020f,0x6a0ec598aa20d2208021000248,0x69ccc5948a1892102021200249,0x69ccc5948a189280802140024b,0x6a0ec598aa4906208021600258,0x4a0eb628c520da2080210002c8,0x69ccc5a8a418921020218002c9,0x6a0ec5a8c54906208021a002d8,0x41ccd62d491040520c06800607,0x5a9283906c104062b41d000641,0x6a928398ac1040b20c21c00643,0x5a9262b107104041b40c2006c1,0x1b58b518a41040941c1d2007c0,0x5b587314831040942805400839,0x6b168398aa104041a421000841,0x6b168398aa1040920c21600843,0x6b1673148a0810312421200849,0x6b1673148a4040312421400859,0x4ad883a8c5104041b4210008c1,0x6b1683a8c51040920c21a008c3,0x6b167328a408103124218008c9,0x6b16a494831040732021e00a01,0x5b1a9514831040839821e00a03,0x6a92c594833990208021e00a08,0x531a9588203150419c10c00a09,0x531a9588203150720c10a00a0b,0x5a54c6948341cc208021e00a18,0x5256c68820390662a010a00a19,0x42d2c51067104062b411600a41,0x6b16a498a81040720c22000a43,0x4314b49067315a208011600a48,0x62daa49488188e101820600a49,0x6a92c598a83906208022000a58,0x42d2c51c83104062b411200ac1,0x4314b49c83315a208011200ac8,0x4b56c5148341cc208011a00bc0,0x4358732d492906208006801838,0x5a0ea4906c315a20801d001848,0x6a0ea498ac5906208021c01858,0x598aa4b10720da20800c2018c8,0x1ad4d618a44a0e20801d2019c0]),
(0x3800c383fe01830ffc00,[0x44c491033b400,0x580209093b460,0x4c684871a500,0x25073088128c00],[16435,20515,30,20491,6,2,22,14,9,560,28715,816,24615,37,25,33,17,1316],[]),
(0x3060c3c0fe01830ffc00,[0x8206b0881a4e0,0x82d481043b060,0x4094086d21d80,0x102540cea58040,0x4c18528690e0,0x8206a5043b060,0x1d05130c153400,0x20ed0314231420],[20531,20515,30,20491,6,2,14,22,9,552,33,24619,1024,41,1572,284,49,816,1292,45,25,17,28719,1308],[0x2b58b5106941cc208007000a18,0x6b16a49068398a208022200a28,0x6b16a4948838c4101822401221]),
(0x2980c3c3f801830ffc00,[0x44c491033b400,0x580209093b460,0x402190ed43120,0x80c485043b460,0x4405a8a3498e0,0x98020ce943420],[20531,20519,1328,292,6,2,30,22,14,9,20515,37,25,28699,49,33,556,1044,1028,28719,17,1420],[0x1358a584073250520c07000a18])]

set_option maxRecDepth 9999 in
private def da_13_2 : Ds := [
(0x303c380e07f7ffe00000,[0xc403056553480,0x4405a8a3498e0,0xc406996550480,0xc41315445b400],[20527,42,20495,10,6,2,34,30,22,18,24603,13,32807,45,424,1412,37,1552,49],[0x334a44a0ec5a86208006c01070]),
(0x19823c00f9867ce001f8,[0x4405a8a3498e0,0x18a06a4821a820],[20531,20507,22,24623,30,1068,14,6,2,25,532,17,49,560,33,9,276,1548,1536,45,1192,41,1436,24619,780,1444],[0x6b16a49483120e101822600069,0x6b16a4a0e628c41010228000a1,0x6b16a4a0e628c4408022a000a3,0x6b16a4a0e62906100822c000a9,0x3b16a4a1a530c4101022a002a1,0x525ac5a0e62906208022e00660,0x6b16a4a0e62906208023000680,0x6b16a4a0e629062080232006a0,0x62d2a69068398a20801a600780,0x6b16a4a0e62906208023400a80,0x6b16a4a0e520c4101823600a81,0x6b16a4a0e62906208023800b80,0x5b58a49068398a20801a200d80,0x6b16a4a0e62906208023a00e00,0x635674a904198a20801d400e80,0x6b16a49483120e101823c01009,0x6b16a49483120e608023e0100b,0x6b16a48c48398a101024001029,0x3ad2a4106c698a208012801038,0x63567314831214102423c01069,0x5b58a498a8390620801c801078,0x2298b2a121018e313414a01089,0x6b16a4a0e628c41010242010a1,0x6b16a4a0e520c4101824401881,0x2b58b5250419cc208024601980]),
(0x9e23c40f8067ce001f8,[0x24cd0088b19420,0x18ad0254220c20,0x4405a8a3498e0,0x15202184a0b460,0x19236940a08880],[20519,20507,22,24627,30,1072,14,6,2,25,548,17,9,33,1300,49,1164,808,1436,45,37,304,1576,41,1196,1536],[0x6b16a4a0e628c44080248000a3,0x6b16a4a0e62906100824a000a9,0x3a56a40c45231a101811800269,0x525ac598a41a0e208021c00278,0x6b16a4a0e3118a101024c00289,0x524ec6ad06290620801be00298,0x3b16a4a1a530c41010248002a1,0x5316d4948311cc102021400461,0x4b58b390662a9020801c600988,0x5b1a8398a41a54208022000a08,0x3b16849483129a101823e00a09,0x5b1aa498a41a0e208021600a18,0x6b16a4a0e62906208024e00a80,0x6b16a4a0e520c4101825000a81,0x6b16a4a0e4198a208025200a88,0x6b16a4a0e62906208025400b80,0x6b16a49cc520c4808025601403,0x5b52a61068398a20801a601460,0x6b16a4a0e520c4101825801881,0x2b58b5250419cc208025a01980]),
(0xe00bc1ce670730001f8,[0x1586088871b400,0x102540cea58040,0x19a50890c21c00],[16435,16411,22,20511,1328,1448,25,1044,49,14,560,45,17,29,6,2,24587,41,33,9],[]),
(0xb00dc38f070001c1df8,[0x21a7104861b000,0x102540cea58040],[16435,16419,16415,1456,1196,304,29,6,2,37,21,18,9,672,14,896,25,33,1036,28715,45,284],[0x399ac5a9282906208025c002c0,0x6b16a4a0e62906208025e00540,0x3b58b524c82906208026001c00]),
(0x2c007c38ec7380001df8,[0x1d86104881b400,0x1ccc408a023420,0x4405a8a3498e0],[16435,16415,26,24611,1328,1448,29,664,18,14,6,2,21,9,24587,1184,304],[0x63568398a418941024244010c9]),
(0xfc1c7f1e0000007bfc0,[0x2507188a123400,0x4405a8a3498e0],[16423,34,30,24603,22,18,42,32815,37,10,6,2,25,24591,13,1456,1576,45],[0x6b1282906732c4102824600391]),
(0x30001ff803f3f7ff8000,[0x4405a8a3498e0],[12339,24619,1200,34,30,26,18,14,10,6,2,688,21,37,1448,49,45,41],[0x5a9ac4a0e62906208026200c00,0x6b16a398a920c4102026401041,0x635493148b1882041c0d401043,0x635492906b1040839815201047,0x6b16a41cc520c41024266010c1,0x6356a290e6188204a0198010c3,0x4b16a41cc520c410340d0011c1,0x5b58a4a0e629062080268013c0]),
(0x3800e007e3f3f7ff8000,[0x4405a8a3498e0],[16435,20527,1072,30,26,2,6,10,14,18,684,33,38,21,41,1444,49,45,32811,1560],[0x6b16a498a820c4101c26a00241,0x6352859cc520c410280d000a01,0x62daa4a0e62906208026c00e00,0x635262a0eb20c4102826601041,0x6354521ccb188204a00d801043,0x629a62a50720c4102c196010c1,0x6356a4a0e62906208026e011c0]),
(0x3fc7f9feffff0000000,[0x4405a8a3498e0],[24607,26,22,18,14,10,6,2,46,42,38,34,29,36915,49],[0x6b16a4a0e629062080018000ff,0x6a9283b0c520c4102c27000101,0x6a507330a4188205a826800103,0x6a0e62b0831040b5240de00107,0x69cc5230620816a4a01560010f,0x6a5075a8c520c4103027200301,0x6a0e6524a41882062c26e00303,0x69cc562c831040a4a019a00307,0x62d4941cc520c4103427200701,0x6a928398a41882062c26c00703,0x5b14941cc520c4103427000f01,0x4358b524e62906208027401f00]),
(0xf00e3df007380001df8,[0x4405a8a3498e0],[16415,26,20531,24615,304,6,2,29,18,14,9,21,24599,49,280,33,28719,41,908,28715,37,688,1448,1024,1536],[0x6b16a4a0a4188e1018276000c9,0x4a1ac5a8e629062080278003c0,0x5250b6b0e61040520c25c00700,0x52568634e62906208025c00b00,0x4b58b428e61040520c26000d00,0x4b56c520e62906208026000e00,0x6b16a4a0a4188e101827a01009,0x6356a398a41892102027a010c9,0x4358b524e62906208027c01c00]),
(0xe60fc70e60000039df8,[0x20ed190450a4c0,0x25073088128c00,0x24ed0086b22020],[16419,30,20519,24627,816,22,33,14,24595,6,2,25,9,284,49,28715,17,41,796,1556,37],[0x61d0b6948648403128236001a1,0x6b16a49483120e101827e00389,0x3156c6a9241a0e208022e00398]),
(0x1c3ff800000001e7bfc0,[0x25073088128c00,0x250a290471b4c0],[12331,38,34,24607,26,22,18,24591,10,13,6,29,2,936,49,41,1456],[0x6b168398a41a84102427c00711]),
(0x10c26060053ac2760f1e,[0x4405a8a3498e0],[16435,16431,20523,24615,168,2,10,5,24591,49,13,45,24611,41,796,936,25,176,33,17,684,29,37,21,944,512,424],[0x6b16a4a0e62906208028000405,0x291ac4a0e65a86208027a00430,0x2b48c4a16a3986208027a004c0,0x6b16a4a0e62906208028200830,0x6ad8a4a0a439862080282010c0,0x6b16a4a0e62906208028401805,0x2b5845a9283986208027601b00,0x4358b4a8c7214201880e001c03,0x5358b398a4100690a028001c05,0x4358b524e6290620800e001c0c]),
(0x308c6060053ac276431e,[0x156a48c2703440,0x154b38c2903440,0x4405a8a3498e0],[16431,16427,20503,24627,560,10,24591,45,41,2,13,5,148,33,25,1060,796,1196,49,936,37,21,24615,29,17,1552],[0x6b16a4a0e62906208028600c14,0x189ac4a8c75a02029022600c23,0x6b16a4a0e62906208028800c25,0x4358b524e6290620800e400c2c,0x4adac3a0855182018819c01c10]),
(0xa827060058873039df8,[0x31ab30c2812880,0x4405a8a3498e0,0x29ac2984409c60],[16435,16427,20527,680,304,6,2,14,17,9,24595,41,21,49,24615,33,816,37,25,29,45,1060,556,24607,1072,296],[0x6b16a4a0e62906100828a01409,0x6b16a4a0e628c4101028c01441]),
(0xc827060058873039df8,[0x31aa1046722c00,0x4405a8a3498e0,0x29ac2984409c60],[16435,16427,20527,680,1172,816,49,14,552,29,17,6,2,25,24587,45,9,37,21,33,41,28707,944,296,1280],[0x619a55a0433914102422c01409,0x2b4cc4a96839062080232014c0]),
(0xe024c6007807c039df8,[0x110b0082931d40,0x29ac20c2511cc0,0x358a3144402c60],[16435,16427,20527,1068,304,6,2,41,22,25,24603,9,14,29,17,33,24595,45,49,37,560,28711,808],[0x614e642da10112312822a01409,0x619a542ce44840312822a01421]),
(0x10c2466006c93c098f1e,[0x31a75a46012020,0x4405a8a3498e0,0x35873092a02060],[16435,20527,20523,20511,812,10,2,412,45,13,5,49,176,656,29,556,33,21,25,41,37,17,1456,24615,168,1060,1432,904,1280],[0x6b16a4a0e62906208028e01045,0x6b16a4a0e62906208029001085,0x3b50c4a966290620802400108c,0x6356a4a0e4188c508028a01284,0x331a55a0445246708022c01304,0x331a542ce44a82018822a01380,0x5b58a4a0a62082019c28601841,0x2b58b4a8c8390620800c401940,0x2b0e442da64a82018823601b00,0x4b56c3a1462906208019c01c40]),
(0x108e466006c93c09c31e,[0x15aa4182202c60,0x1daa4906013020,0x4405a8a3498e0,0x35451882801cc0,0x35470806911480,0x35452046b31c00,0x35652050a32400,0x354730c2c21440,0x358730d2a22040,0x356562023024c0,0x35875a46112080],[20531,20527,20523,20511,10,412,2,45,49,13,172,29,5,21,640,41,33,808,1184,25,1060,37,148,1552,1432,904,24615,17,1564,1456,1580,552,1304,1296],[0x3a9ac21403404464ac28e00125,0x6b16a4a0e62906208029200185,0x6ad8a424a43982018829200225,0x2d8a424a13988d10c28e00285,0x6b16a4a0e62906208029400305,0x32d886952451c4308016000324,0x331682b5474902010c16000381,0x189ac524e65a02029023e00423,0x6b16a4a0e62906208029600425,0x6b16a4a0e62906208029800450,0x6b16a4a0e62902018829a00451,0x6ad8a424a43986208029a00454,0x6ad8a424a43982018829600485,0x1b44c4a968398a408023e0048c,0x6b16a4a0e62902018829c00851,0x335855a12a3906208024800b20,0x6ad8a424a43986208029c01054,0x331a542ce44a82018824801380,0x6b16a4a0e62906208029e01850,0x29d845a12a6986208025001b00,0x4316d219474946208015e01c10,0x42d8d3112551c2018815e01c40]),
(0x10b24c6007887c038dd8,[0x9aa484a71ac00,0x1daa484821b000,0x4405a8a3498e0,0x9aa484a01ace0,0x1daa484801b040],[20531,20527,20523,20511,2,24583,49,29,812,17,45,41,25,1060,21,560,33,20491,9,168,1280,13,5,392,1304,684,276,912,268,908,1564,37,1560,1432,1552,24615,1184],[0x11d8b4292530c8d0801240012c,0x424ca3ada220cac0801600018c,0x130eb429a51988908012400198,0x6b16a4a0e6290620802a00022c,0x6b16a4a0e6290620802a200231,0x2ad4d209033a5860802860028c,0x6ad8a4a046214670802a000298,0x6b16a4a0e6290620802a400308,0x514c742da220d2c08029c0030c,0x535895a0e6290620801a400318,0x531a95a046214670801a400328,0x43587590aa199220801bc00330,0x4b5681b1473148208016200384,0x518a742d821912d08029c00388,0x6356a4a0e628c4020429600425,0x808a2ada641d2c18814a0042c,0x6b16a4a0e6290620802a600431,0x6b16a4a0e6290620802a800441,0x5b1aa424c71904508029a00443,0x388080a9a520ccc4ac2a600449,0x6b16a4a0e6290620802aa00451,0x6ad8a4a046214670802aa00461,0x6b16a4a0e6290620802ac0048c,0x62daa4a0061944720429600491,0x900a2ad863a12d18814a00498,0x6b16a4a0e6290620802ae00825,0x6b16a4a0e6290620802b000a24,0x1b5423b1694148608013a00b04,0x335855a12a3906208024a00b20,0x299ac4a84440ceb08022c00c24,0x62daa4a0051984709028e00c41,0x3b1ab428462146908012400c60,0x6ad8a4a046214670802ae01091,0x6ad8a4a046214670802b001290,0x331a55a04a21c6908024a01310,0x1a9a23b0c92a08b08013a01380,0x6356a4a0e530c4009028e01441,0x3b58b429262906208012401450,0x2b4cc4a9641a0e208022c01490,0x6b16a4a0e6290620802b201841,0x3b16d10d04329250801c401940,0xa8c03b1a8224ab18814e01b00,0x3b16d10d04329250801b801c40]),
(0x11c2466003cc36060cde,[0x2da6624a022020,0x19ab380892a820,0x1dac3046912800,0x31a75a46012020,0x4405a8a3498e0,0x19aa484a722c00,0x1daa4846613000],[20531,20527,20523,20511,18,684,10,2,45,29,168,25,784,49,5,21,432,41,904,13,37,24611,1424,1544,33,1060,1280,1184,796,920],[0x6b16a4a0e6290620802b400215,0x12d896a0ea298640801a400314,0x4b5683b14629062080164003c0,0x5b58a4a040310a309c2aa00415,0x3a8ac189a84ac202182b000851,0x6b16a4a0e6290620802b600a50,0x3954c1890d0812b2182b001085,0x6ad8a4a0c7188a40802b601284,0xa9004b1ab188e629014c01b00]),
(0x12c2706006c931898f1e,[0x4405a8a3498e0,0x2d806a46412020,0x31626a02602460],[20531,20527,20523,10,24591,2,24583,13,5,41,49,816,532,21,428,424,1536,45,920,1184,1424,1416,33,24599,37,29,17,25,1288,1280,24611,1060,1180],[0x6b16a4a0e6290620802b800130,0x114cc4a9674346408022c00134,0x299272358a42c62080248001b0,0x32cad21d88524620800c4001e0,0x3156d39149620201880c4002b0,0x6ad8a424a4398201882b8002c0,0x118ac5250d59c2019022c002c1,0x2a4c76910b62820188248002e0,0x6b16a4a0e6290620802ba00320,0x6b16a4a0e6290620802bc00330,0x22566694ea6206208010400360,0x6ad8a424a4398201882ba00380,0x22d262b5883a82018810400390,0x6b16a4a0e6290620802be003a0,0x6ad8a424a4398201882bc003c0,0x6b16a4a0e6290620802c000405,0x5b58a424a10088730c29600415,0x5b58a4a04519cc40802ac00434,0x5b1aa4a002284c321c29600445,0x291ac524e65a020188244004b0,0x5b1aa42467114203102ac004c1,0x2b48c4a96839862080244004e0,0x6b16a4a0e6290620802c200814,0x6b16a4a0e6290620802c400815,0x6b16a4a0e6290620802c60081c,0x299ac524e45a02018824200830,0x5b14d10d2829c8608028a00834,0x6b16a4a0e6290620802c800914,0x62daa424c43942018828c00930,0x29d8b52126690620800ec00a30,0x2b5444b1673206208014600b10,0x29d865a12a6906208022a00b20,0x62daa4244038c2431429000c05,0x3b1ab428a4498201880f000c0c,0x5316d10ce62a48808028a00c14,0x299ac524e45a02018822800c30,0x6ad8a424a4398201882c201041,0x6ad8a424a4398201882c601043,0x6ad8a424a4398201882c401045,0x2b4cc4a96839062080242010c0,0x5a98d188a74a02021828a010c1,0x2b0eb429a4498201880ec011c0,0x6ad8a424a4398201882c801241,0x6356a4a0e53106208028c012c0,0x2a9a4624c859c2018814601340,0x2b0e642da44a82018822a01380,0x3b58b52126290620800f001403,0x6356a4a0e3100c509029001405,0x52d8d188a93982022028a01441,0x2b4cc4a96839062080228014c0,0x5b58a4a0a10088619c28801805,0x2b5845a9283986208027e01b00,0x32d2d291883a82018810001c03,0x52d8d100a4398291a02c001c05,0x3256d214ea6206208010001c0c]),
(0xc825c60058878039df8,[0x28ec28c4603480,0x298730c2513480,0x110b0082931d40],[16435,16427,16415,24623,812,1180,29,560,14,49,17,6,2,25,21,24587,1280,9,33,41,28707,296,1456],[0x52c4d38d85219010242ac01489,0x334e94316a2906208012001498])]

set_option maxRecDepth 9999 in
private def da_13_3 : Ds := [
(0x128e49e0053ac816431e,[0x14ed10c2b02920,0x28ed0046611480,0x14ea48c2b03440,0x28e52046613400,0x4405a8a3498e0,0x28e46846611400,0x1cad0292418820,0x14e968c2b02840],[20523,20511,20503,10,24591,2,24583,13,5,29,49,640,560,812,1180,424,1428,33,1288,21,1060,912,1304,41,45,25,24627,37,17,1184],[0x218e94316a6942018810600123,0x6b16a4a0e6290620802ca00290,0x6b16a4a0e6290201882cc00291,0x6a0c5230eb524620802cc00294,0x6b16a4a0e6290201882ce002a1,0x131656a0c74a82019024a00311,0x228c53b1a85a46208013e00380,0x62d2d115483982020c2b000381,0x62d2d31148394201882b600390,0x331442b5674a062080104003a0,0x38028229856892b19829600445,0x6b16a4a0e6290620802d00044c,0x620471ada4524c50802c800464,0x6a0c5230eb524620802ce00494,0x291073352c5a820188118004a3,0x6b16a4a0e6290620802d2004a5,0x2b58b5112839862080118004ac,0x6a0c5230eb524201882d000823,0x3a8ad10181410664ac29600825,0x4316d10ce42a8204981c400941,0x62c8a4a1a238c203142c800c21,0x51d2c215a8598201882be00c60,0x2310b4a9a629c2018813e01090,0x6150732d49688830802b001094,0x2310b4a9a629c2018813801190,0x120e9530cb2b46408024a01214,0x611072ad49698620802b601290,0x6b16a4a0e6290620802d401310,0x228c53b1a85a46208013801380,0x2314d299674a0620801060140c,0x334e94316a2142018810401490,0x40c85530eb689260801c401844,0x29d095308b6986208025801940]),
(0xd0266600833c6180cde,[0x8653a92c219a0,0x4405a8a3498e0],[16435,16427,20511,20507,1456,412,10,13,2,5,18,49,172,29,45,21,24599,25,37,680,24615,1060,1296],[0x6b16a4a0e6290201882d601411]),
(0x3c00079e033331e7b300,[0x3088080e331440,0x11854182b008e0,0x300829067104c0,0x181408aa21860],[20531,24623,432,10,34,2,26,18,684,944,49,29,13,1160,37,21,5,1560,144,1544,928,1448,45,41,1280,1424,512,416,1176],[0x6b16a4a062398202902d800111,0x6b16a4a062398a40802da00114,0x229285b0203b4432982c800115,0x6b14b4a0a4080623982da00141,0x495844196d080433a82cc00145,0x229095b043298203b42c800151,0x4948c418433a96d0802cc00154,0x6b16a29128188e60802dc00344,0x4a90d188205b0e629021400413,0x229285b0203b4622982c600511,0x3316a424623b4850802da00514,0x4a9a8188e6290205b021400831,0x229095b062298203b42c600911,0x3314b42485080623b42da00941,0x4a1aa39862080a45b021800c01,0x5a9ac4a062080a439820c00c03,0x4a14d398a45b06208021800c10,0x6b16a290624a0203982de00c11,0x5a98d4a0a43986208020c00c30,0x6b16a4a0a4188203982e000d01,0x6b14b4a020398a41882e000d10,0x5a9ac4a0e6290620802e200f00,0x4b50c5a862080e62901440100f,0x41ccd290205a58a18811801017,0x131ab081493148341c21c01033,0x6b16a29128188e60802e401044,0x6b16a18928080e62902e601045,0x6b16a39928290620802e80104c,0x4292c1896d2902031c2e40104d,0x6b14b188e6291280802e601054,0x491650818d418ea10c2ce01055,0x41da62918a188205a411801071,0x6b14b39862081282902e8010c4,0x6b16a4a0e6290620802ea010cc,0x32d87080624254d2902e4010d4,0x4b5885a8e629062080144010f0,0x4b50a5b020188a43982120110c,0x434c75a420290626281140110d,0x4316a4b46231c202142d801111,0x3148c4342051d691882d001114,0x31584435691882051c2d001141,0x6b16a4a0e6188a40802ec01144,0x534cb424ec080622902de0114c,0x4b5485b0a439820188212011c0,0x5356642462290ec0802de011c4,0x434e65a46262820290114011d0,0x5b54c39820188a44a02080130c,0x635062912b188ea0802e401344,0x5b58a398a44a020188208013c0]),
(0x114207e0033cc671b300,[0x40a4144d1b080,0x4405a8a3498e0,0xc4a49c26031a0,0x9aa48c060b0e0],[16435,20523,1456,20495,10,2,136,45,13,5,940,33,37,24615,49,21,680,176,17,784,41,1060,25,24595,1184,1308,1300],[0x291ac5a928398620802ee00450,0x6b16a4a0e6290620802f0004a0,0x6b16a4a0e6290201882f2010a1,0x6b16a424a4398620802f2010a4,0x6356a4a0a4188203982d601301,0x6356a42462290e60802d601304,0x6b16a4a0e6290620802f4018a0,0x2b5845a928398620802f601b00,0x4356c4a8a4398201881d801c20,0x4356c524e6290620801d801c80]),
(0x115207e003cc37940cc0,[0x4071298d48cc0,0xdaa4142403040,0x94369028018a0,0x4405a8a3498e0,0x2843300872b420,0x8640a8a6401a0,0x4066354710d20,0x1a66044750d20,0x5aa49c6613000,0x35433848c29800,0x2843300a723420,0x40a49c6d130c0],[20531,20523,20507,688,2,20487,5,49,13,432,25,9,33,1432,256,17,45,41,21,1060,288,936,136,1308,24615,1556,140,176,1300,1032,29,1184,776,1536],[0x6b16a4a0e6290620802f800145,0x1218b4a86d31c8508013c00154,0x6b16a4a0e6290620802fa00254,0x6b16a4a0e6290620802fc00305,0x4b56862862290e60801f60030c,0x13166694672214908020200314,0x131602b48a1a50131c1e600341,0x6b16a4a0e6290620802fe00344,0x189ac5a928398a408030000454,0x6b16a4a0e62906208030200498,0x6b16a4a0e629062080304004a0,0x6b16a4a0e629062080306004a1,0x6b16a4a0e629062080308004a8,0x6b16a4a0e62906208030a004b0,0x6b16a4a0e62906208030c004d0,0x6b16a4a0e62906208030e00b40,0x5316d208a91a0e60802d600c50,0x5356c31127414620802f200ca0,0x4356c524e6290620801de00cc0,0x4358b4a862398a408013c01428,0x6356a4a0c7214620802f2014a0,0x6b16a4a0e629062080310018a0,0x3316d110672a1490801fa01c20,0x1316d310ea2a5030801e001c80]),
(0x113219e000ff01e1b300,[0x2a6346512080,0x148a49c0d0b0c0,0x4405a8a3498e0,0x3541188a821800,0x3545004cc38c80],[20531,20523,1456,20507,18,10,408,2,21,144,5,640,25,45,13,49,41,664,776,29,24611,936,37,1184,1308,33,1060,784,1580,136,1536],[0x6b16a4a0e62906208031200215,0x3b16a424a410ccd0802f200254,0x131686a8690808531c1f600305,0x399ac5a928290620803140044c,0x6356a424a4188e608030c00454,0x6356a4a0c7080a418830a00485,0x6b16a4a0e6188a4080316004c4,0x6a9682a48c398620801ec00780,0x6b16a4a0e61882029031801301,0x3b5865a9282906208031a01b00,0x4296d324ec290620801ea01c80]),
(0x214207e0033cc671b300,[0x14c20468134a0,0xc4a6b0e132400,0x25073088128c00],[16435,16427,20495,10,20487,2,13,5,24615,680,21,552,41,25,944,17,49,45,784,1072,33,1184,136,384],[0x6356a4a0c7214620802f4014a0,0x4356c4a8a4398201881d801c20,0x4356c524e6290620801d801c80]),
(0xccd87fe000001e7b300,[0x242d22047180a0,0x25073088128c00,0x148d4a16139800],[16423,34,20503,18,20487,2,26,5,24607,21,10,29,24591,13,49,928,1160,37,45,1324,144],[0x6b16a29128188e60802f600344]),
(0x230707005827063e1d8,[0x204b324a3610e0,0x2da95090160c00,0x29a26146059820,0x31aa4acc02a020],[16435,16431,16427,20519,808,300,41,45,1072,49,680,37,17,428,33,21,24607,25,1,24595,9,13,5],[0x3b58b42926290620801bc01c10]),
(0x540707004c23261b31e,[0x204b324a3610e0,0x2d8a4846413400,0x354c200411aca0],[16435,16431,16427,20519,808,664,41,49,536,45,432,37,10,21,13,1,17,24611,24607,33,5],[]),
(0x15681d81300c1e53e80,[0x10c50356a38900,0x18871350928160,0x4a334680a480,0x8033354b09120,0x4405a8a3498e0,0x350c028e329020,0x3588184e02a540,0x356c124e129860,0x358929c261a160,0x358a394640ad00,0x358b08ca23a920],[20531,20527,20523,20519,680,36,41,17,9,512,45,49,272,37,25,1,33,776,21,1028,29,800,428,1048,1180,24,24583,1424,13,5,1300,1420,1288,1152,932,300],[0x81ac5a928398a418831c00055,0x6b16a4a0e62906208031e00066,0x6b10952ca43982018831e00099,0x182852ced4b0432142f800143,0x3b54c12065310205a42a200162,0x6b16a4a0e62906208032000183,0x3b54c320a4188205a42b4001c2,0x3356a41d89080a41882b400283,0x1356a41d89080c51902a200289,0x19015a88510d2c3b42f8002c1,0x6b14b42420188a4398320002c2,0x230ca5b4e92a04018415c00303,0x534e562c890806232029400341,0x4b56862862080e629015c003c0,0x3b448530205a4653102a200426,0x3b4c8530205a4a41882b40042c,0x194b0a043214ed4b02f800434,0x6b1285a862080e629032000438,0xb40a5b0624a0a439813c00503,0xb56c028a4398624a013c00530,0x196a4052c3b48510c2f80081c,0x6b10952ca4398201883200082c,0x3b50662862291690802b400838,0x3b502628c4195690802a200898,0xb58b50128188e629013c00a0c,0xb54062ce62912818813c00ac0,0x4b58a5a0e62906208015c00c0c,0x5358b394623208908029400c14,0x2316d32840184e92a015c00c30,0x2c4a634684848629c1e601302,0x2d426b0a7219211a01e601380,0x2dac509211a0a72181e601c08,0x2d8d1288629c684841e601c20]),
(0x542985810c03671b31e,[0x31ab284493a800,0x4405a8a3498e0,0x25ab284cc39000,0x358a4846412c00],[16435,20527,20523,20519,424,10,37,2,13,24583,41,5,45,944,24595,49,29,17,1200,25,784,33,536,21,24611,172,1180,640,1044,1288,1408],[0x628e66ac692a08208029c010a4,0x6b16a4a0e629062080322012a0,0x4352a5b0e62906208015e01320,0x4354962ca43982018815e01380,0x628e56ac293200220c2ae01405,0x531ab39483488c80802b001424,0x628e26ac291a0043142c401805,0x2354562d283982018814601a80]),
(0x50e81d81300c1e63fc0,[0x19a859c24024a0,0x2dac31c64124a0,0x4405a8a3498e0,0x2d8929c46191a0,0x358a3946812c80,0x358a48ca122c40],[20531,20527,20523,812,18,10,2,152,25,37,1176,680,45,1416,21,768,49,29,33,428,5,24611,13,41,1180,928,1296,1572],[0x3002852ced4b0432142f800055,0x6356a4a0c72906208032000095,0x2912a6b10b0806239825600143,0x498ad12067228205b024a00151,0x3b58a40969080861942a000285,0x6b16a4a0e618820290324002c1,0xb56c029282906239814200530,0x5b54c2a42021cc340829400815,0x2a8e66ac691102043029c00851,0x2ad266a8671110c08029a00854,0x6354b3a0c5188204902bc00a41,0x3b505628860812b1882d000a44,0xb54062d28290e618814800ac0,0x49968628ed080a418816401380,0x32dac3a9092906208020601430,0x2a0c969c6a1116c0802cc01814,0x6250d59d46080a41882e001a80]),
(0xb24c4c11887c038dd8,[0x2560688c761420,0x1d4d004891b040,0x256d004c72b040,0x31ab3850032920,0x4405a8a3498e0,0x9a951ca158c00],[16435,20527,20523,20519,1064,2,24583,45,49,33,41,816,276,676,25,37,17,29,5,21,9,560,13,268,412,912,1072,1440],[0x130cb391aa495030801b0010d0,0x13166690e5429230801b001250,0x3994c291021ad2d08029c01290,0x3998a410ab4886d08029c012c0,0x2b4cc4a9641a0e208024a01490,0x2b5865a9283906208024a01a40,0x4b58b520e6290620801a401d00]),
(0xae4c4c11887c0391e0,[0x4075a46d51440,0x1d4d1048960c00,0x4021b56749540,0x40951cad58c40,0x222b4eb50d20,0x1d426848960c00,0x4405a8a3498e0,0x34653848932800,0x34a3484c722c00,0x28e36340808880,0x2da5124c143000],[20531,20527,20523,20519,2,20487,49,5,640,944,21,13,41,33,1068,45,17,29,25,804,408,168,1564,780,37,540,912,1572,1408,1280,9,1456,1576,24587,1328,1440,1580,532,656],[0x189ac5a928398a40803260002b,0x6b16a4a0e629062080328000cc,0x1ac4d2218649d450801ae000d8,0x6b14b3a124198a208032800234,0x1ada262087519250801ae00270,0x4b1a85a8e31040531032000505,0x4b10d3a96100c4531032000905,0x5356c320e520c410242b400d01,0x1adac514c9410470801de01284,0x52da6611251a0470802fe01290,0x52ccd49188114670802fe012c0,0xadac514c9011071881f201484,0xad8d31544424071881f201a04,0x12d8d31544424670801e801c04,0x32d8d114e45212308020201d00]),
(0x2b24c4c118878038dd8,[0x8ed0046b2a920,0x8e06a46b51420,0x8ed0246b51420,0x110b0082931d40,0x1c4a2b42402460,0x2d2c2b428008c0,0x34ea28c2800880,0x256d080c72b040,0x354c1902601d00,0x34ea4846c20800,0x356c2982402500,0x358a3202302c80,0x356c104ca42400],[20531,20527,20523,684,2,24583,21,1172,45,29,37,268,1064,41,49,25,13,9,560,17,912,668,804,296,33,5,1440,1416,1328,1572,1068,1180,1176,1288,1536],[0x6356a4a0e5310620803280004b,0x1892d219853a90b08024c000ac,0x6b16a4a0e62906208032a000b1,0x62d2d02145218670882a2000c9,0x62d2d02144114670982b4000d1,0x3984c191a9428ab0801b00012c,0x3b1a65a845411230801b000270,0x2b54b399231310009029400291,0x6b16a4a0e62906208032c002b0,0x28a73058d5912810c292002c1,0x62d2d12145198870802a0002e0,0x5180b0a1a2190ac3a42f800505,0x31c4b191a9520ac0801fe0050c,0x1d8a410a9585a610c2920080d,0x6354b399241a0a20802a00082c,0x6354b39923220a00882a200849,0x2ad2d031481186709029400905,0x6354b39523120800982b400909,0x6a8ec111632a0c908032a00921,0x6a8ec111632a0c908032c00924,0x1b5825a928398a408024c00a60,0x52da6610051a0413a42f801211,0x32da762045511230801fe01250,0xadac514c9011071881f401403]),
(0xa827043140873039df8,[0x4405a8a3498e0,0x31ab3204302880],[16435,20527,20523,680,304,6,2,14,17,9,560,49,24607,25,41,45,21,1068,33,29,676,37,796,1164,920],[0x31d4c291095886103429c01049,0x629a75992540c410102be01441,0x5a9a561d04484031182bc01501,0x2358b1a928398a20801d401540,0x5316d20ce6289010242c801809,0x5316d220e628c410242c601901]),
(0xa624c4c10087c039df8,[0x4405a8a3498e0],[16423,20531,1328,1064,292,6,2,37,22,14,25,9,24603,17,45,24595,49,41,29,33,1408,1068,24607,816,1556,1292],[0x5b1a9520462146101c2a000229,0x498ad3910102d8312824800289,0x315a9629641a0e208023800298,0x6b14b4a0e6290620801a800980,0x2b5073254b60c410102d000a21,0x22d836a9262a0e208021600a60,0x2316d1a9262a0e208021a01500]),
(0xaa24c4c110878039df8,[0x4405a8a3498e0,0x34e920c460a8a0,0x34ea28c480a480,0x3527314440ac60,0x352b1944809cc0,0x3527104aa1ac00,0x3547410450b060,0x354c1904609d00,0x3547104891b000,0x3569104c72b000,0x3569418430b0a0,0x356c298440a500,0x358a320430ac80,0x358b220450a8c0,0x358a1050722c00,0x358b1050932800],[20531,20527,20523,684,6,2,24587,25,17,37,13,916,816,29,21,45,49,41,33,9,1068,560,1176,1064,1440,1552,1292,424,804,420,1312,668,540,1560,1428,912,1164,1536,1408,1280,1152,896],[0x6356a4a0e628c8100832c000b1,0x62d2d399452206100832c00249,0x20da96196a414e2080252002a8,0x2346c4a9662a0e208025200498,0x62567695464106100832c00509,0x628ed48d642a0c100832c00921,0x235835a928398a208025200a60,0x61d4969163414c100832c01051,0x231ab1a12a31ca208025201510,0x2316d4a0672a8c208025201940]),
(0x1502464610c8361e0cde,[0x258b384a623400,0x256c304a723400,0x102540cea58040],[16435,20527,20519,20511,1068,176,2,18,29,10,37,21,13,412,5,45,24599,41,1048,676,904,24619,49,25,1168],[0x52da561d06080891882bc01284,0x629ab3a089314620802c601290]),
(0x14c27041960831898f1e,[0x258b3846413400,0x256c2046713400,0x4405a8a3498e0,0x348a481012ace0,0x34ea480c12b080],[20531,20527,20519,20511,10,2,24591,29,17,1068,13,37,544,21,816,49,420,25,45,1564,5,656,1560,168,916,24619,41,932,33,556,548,1160,532,404,1280],[0x3984b191a82b12a0801fe000b4,0x5358759043281060a432a00225,0x435875a8a9310620801c20022c,0x53587590432a50608032c00234,0x3b1aa40cc41152b08029a00294,0x531a758d242890608032c002a4,0x3b54c291095982018829e002b0,0x534ec29166424201882d4004b0,0x53587590a3124c80802cc00a14,0x531a758d24114c80802cc01284]),
(0x450e0606b020199b21e,[0x31a7580c552420,0x4405a8a3498e0,0x25435875a480,0x358952c0209460],[16435,16431,20523,20519,936,428,45,37,300,49,5,176,2,41,13,1024,25,29,24603,21,24599,33],[0x1358b52468290e60801ae01a08,0xb58b40149398a41881e201c20]),
(0x30c106198c3fc0000cde,[0x18ed10c245b0a0,0x4405a8a3498e0,0x1ccd1102562c60],[16415,26,20531,20527,1200,152,2,29,21,18,684,5,49,37,1296,45,10,41,24591,13],[])]

set_option maxRecDepth 9999 in
private def da_13_4 : Ds := [
(0x940e0618a0300760cde,[0x110b0082931d40,0xc4b3b125221a0,0x3569288030b080],[16435,16431,20523,20519,944,172,2,49,29,13,420,10,41,5,33,1032,21,24603,45,17,536],[0x5316d290e3088093202a201805,0x2b0cb221a93a8620801e401c20]),
(0x454a66608c808780c9c,[0x8685348029cc0,0x10a24b4e01ad00,0x14874b46c12160,0xc455350c218e0,0x4405a8a3498e0,0x34824a0e619400,0x864334e02a900,0x14835b50c124e0],[20531,20527,20523,20519,424,44,37,33,13,688,17,25,1044,1,1028,9,21,556,780,45,8,49,29,276,41,5,24583,1168,776,416,1428,1424,1292,1436,524,1280,24607,816,684,1448,296,1572,804,32,1564,400,648],[0x256c32907214430b42b400095,0x80e66214d194444ac30800115,0x290c810cea5a5ac00431e0011a,0x2910650ce26b16900431e00126,0x98076a14b10c854b030a0014c,0x6b16a4a0e62906208032e00182,0x4012659daa214430b032e002c1,0x98e05a14d214434b030a00330,0x2258b2a906004433b431200485,0xb58b02149398a41881f60048c,0x2256c3290510c013b431200891,0xb56c4a140290e61881f6008b0,0x6b16a4a0e62906208033000c03,0x6b16a4a0e62906208033200c81,0xad8d118a722909180202010a8,0x4b56c32907290620802b401128,0x5a9ac100a1219071a432001148,0xadac42464398402a81fc01242,0x6b16a4a0e629062080334012c0,0x5a98d080a241c861a432001320,0xb58b50128398a418833601c80]),
(0x30c10658103f01860cde,[0x14895b4461a8e0,0x1ccb4b4050b080,0x4405a8a3498e0],[20531,20527,432,10,26,940,18,2,21,664,29,13,1032,41,45,1280,33,5,168,1296,49,24615,37,944,1544,912,1560],[0x53040285ab219071a432000055,0x31da852c2010c854b030a00415,0x6b14942ce6080622901ec00603,0x425ac52c20398a41881ec00b00,0x4b107214625b42032832600c11,0x1896d628e6290204a02ea00c30,0x52c62391ac080c92a02fa01045,0xb40a62d28398a41881f80120c,0x2ad043a5ac189460801f001244,0xb56062928290e618820e012c0]),
(0x60ca66608c008180cde,[0x4405a8a3498e0,0x21a71882501880,0x1da8290030ac40],[16419,16415,20531,1456,1324,1184,33,424,10,13,2,29,21,5,156,18,1024,684,20507],[0x3998d52169188202901b400183,0x5a5ac28d460804741032800185,0x5a58d30d4511c2041032800191]),
(0x73278419c3300000cde,[0x1ccd214030a840,0x102540cea58040],[16415,26,20523,20515,20503,18,29,1552,21,2,5,24583,13,10,416,49,45,33,41,24623,37,152],[]),
(0x114b878013035840f1c,[0x4405a8a3498e0],[16435,20527,20523,20519,552,300,37,944,29,17,49,45,680,33,41,788,21,5,20515,13,24591,152,25,256,24,9,1,288],[0x81ac5a928398a418833800045,0x6b16a4a0e62906208033a0004a,0xadac18909218a03a81ae01092,0xa0061958d22c4a49c2f801130,0x5a98d01c8510c2941832a01190,0x4a1ac21802284eb50c31e01222,0xa0c02156d1b04a49c2f801380,0x358b099493a0622901fc01412,0xb1ab39900208aa1a41e601428,0x531ab080624a0e62902fc01430,0x356c399090a8622901fc01882,0xb16d218403a0aa1a41e601a08,0x5316d4810208ce62902fc01a80,0x6b16a4a0e62906208033c01c02,0xb58b52500398a418833e01c08]),
(0x514b878013025840f1c,[0x4405a8a3498e0,0x34014196750880,0x34433214558120,0x34814194761400,0x15a33218251120,0x1da1419805a480,0x25a33216261ca0],[20531,20527,20523,20519,552,300,37,25,17,944,21,9,680,41,33,29,1036,1,44,1024,772,49,45,13,5,24591,1572,928,544,32,1564,1176,664,280,1556,1552,24583,1444,1436,1200,1416],[0x256c128a33902d4182a200047,0x1002a4acc76906c41431e00066,0x2d2c128a3698274102a200072,0x258b20cea289060b42a20010d,0x310a810d69035413b031e00119,0x312b20cea335050882a200138,0x80e6620656892b51030200145,0x6b16a48500398a41883400014a,0x9c061958822d424b430200170,0x3110500da912d413b031e00189,0x1280121dab2b1061a431e00198,0x101416ac874986c41431e00246,0x320856a403604eb50831e00262,0x2d896a8c3114274102a2002c2,0x316930daa21d050882a200388,0x9cc0215681b1424b4302003c0,0x2ad21208e36a80861833400419,0x2ad2138c825358602033400426,0x1a8266916511c0862433400889,0x1a826595a43898902033400a06,0x4316a4b4e62906208033c00c03,0x6b16a4a0e62906208034200c05,0x4316a3992d2142018833c00c0c,0x18546691654240261c33401098,0x18546595a44a18700833401222,0x42d8a4b4e61006509033c01412,0x42d8a3992d0082419433c01428,0x6ad8a4a0e61006509034201430,0x42d4c1340649c6509033c01882,0x42d4c0184d3a42419433c01a08,0x6ad4c1200649c6509034201a80,0xb58b50128398a418834401c02,0xb58b4a14031c6229034401c08]),
(0x3c00218668c3c67e001e,[0x11ac594020a460,0x4405a8a3498e0,0x34ac4846611000,0x34ac58c2701040,0x10ac5b4020a460],[20531,20527,816,684,18,10,2,24591,45,37,21,25,1168,41,920,5,33,29,49,1316,1192,1424,13,1440,24583,944,676,1024,424,160,1544,1288,648,1536,640],[0x6b16a4a0e6080a418834600105,0x418656348b0044a49c2f800115,0x31c446a0ab081434b030800185,0x2316a4a0e6080ad10c34600245,0x6b1285a8c70806229034600405,0x4198d19564005271282f800415,0x39988195640812d50830800445,0x398656208b081424b430200505,0x39988195640812d50830a00605,0x4acea20c45634204182a000611,0x6b16a4a0e6188a408034800644,0x231285a8c7080432b434600885,0x398656208b081424b430a00905,0x4ac833a8a2635060802a000914,0x6b1285a8c71882029034800981,0x6356851927290620802de00a30,0x225ac521671882029824c00b01,0x5b106290e96a86208032400b10,0x225486b0eb188a608024c00e04,0x5b0a4419276a82018832400e10,0x399ac5a9282906208034a00f00,0xb40862d2a3986229020001043,0x6b16a4a0e6080a418834c01045,0x6b1285a8c70806229034c01085,0xb58b02149398a41882000108c,0x6b16a4a0e62906208034e010c0,0x6b16a4a0e618820290350010c1,0x6b1285a8c7188a4080350010c4]),
(0x650b878013035060e1e,[0x110b0082931d40,0x34e44a02501840,0x356a48c2503040],[20531,20527,20523,20519,2,24583,37,21,9,552,41,17,656,25,49,5,45,940,33,29,284,13,816,1176,24611,1200,300,680,1572,1556,1416,928,800,544,1548,1420,1292,1536,1408,1280],[0x4b56c11ca35102032032a00071,0x4ad8d01c8510c2a32032a00095,0x6b16a4a0e62906208035200109,0x6a0c2614e95906a0803400010b,0x5040241dac2acc41a431e00119,0x198475158d42d240801fe00134,0x5080121dab2b0c81a431e00149,0x1b44c5a928398a408034800170,0x5004121d6d430c51a431e00189,0x189ac5a909218a708034800194,0x316a4a0e6290620b435200225,0x4b58b51c831142032032a002c1,0x19cc2415ab2312a0801fe00360,0x198e24156d531240801fe00384,0x1b5823a8c85a4a4080348003c0,0xb58b019493a0a418820400413,0x6b16a4a0e62906208035400415,0x490a30056c3b5424182a200419,0x1b58b5244641ca40801fe0042c,0x6ad8a4a0c71106508035400431,0x6b16a4a0e62906208035600434,0x5358b41820208e51a431e00509,0x4b16d028a438c224182a200511,0xb56c39909028a418820400883,0x6b14b2a08649c6208035400885,0x49065385ac02d424182a200889,0x5356c21840404e51a431e00909,0x4b1ab3a864014224182a200981,0x1b56c424e6508a40801fe00a0c,0x6ad4c120874986508035400a81,0x6b14b2a08649c6208035600a84,0x49464105ab030ea32032a00c05,0x1a506595a22314708034800c0c,0xadac39928228a018820401043,0x48c853858d12d404182a201049,0x6a98b2a0c411c6908035401061,0x52dac21802284e81a431e01109,0x4b56c128a3390204182a201141,0x1adac424c7208aa0801fe01228,0x6a96c120e42986908035401241,0x6a98b2a0c411c6908035601260,0x48ca41056d530e032032a01421,0x1a1265944d3b14408034801428,0x48c855058d12ce032032a01a01,0x1a0c93958d5894408034801a08]),
(0x1054b878013035860e1c,[0x21261158438da0,0x25033b0ab119a0,0x20a96984719180,0x1cc14b08b021a0,0x20ad3244720d80,0x15032352a61840,0x4405a8a3498e0,0x258868ce232ca0,0x20a33304723520],[20531,20527,20519,20515,544,656,45,33,17,940,25,21,49,272,9,29,176,1,41,5,804,37,1300,1180,1032,768,1176,928,912,932,1556,13,424,664,1160,256,24,1416,1444,288,540,1540],[0x1018b099493a06d2141fc00095,0x59521208e36a90061833400149,0xb40c5a928398a418834c00170,0x6356a4a0e62906208035400194,0x224a30056c3b44a4182a200198,0x5b54c110082a46709833400249,0x31476ad064942220c32a002c1,0x329ab080a4124683b031200305,0x11d88205aa0152b19829400384,0x6b16a4a0e6290620803580042a,0x1116a2b528198ec00433000885,0x11968385aa00d2c2142fc00a84,0x11541219ab3a50060c3200102a,0x19ca400589335425a030601062,0xb58b525073148018835a010c2,0x531ab29020488e640c31201422,0x429ab39820208ac48c1e601428,0x896919d8a3010d2142d601a08]),
(0x10c0b878013035860f1e,[0x110b0082931d40,0x212539864131a0,0x352b31c401a180],[16435,20527,20519,20515,544,432,10,25,2,37,5,13,24583,45,29,33,928,24619,41,176,21,17,49,816,1072],[0x629ab080624a0e62902fc01045,0x629ab18820424a43982fc01105,0x6b16a4a0e62906208035c01a80]),
(0x10d0b87801c0c461a0de,[0x25013b0ab019a0,0x18e44a065131a0,0x25013b0ab69800,0x204b324a3610e0,0x1ccc10d0b491a0,0x34aa3102302040,0x250c680cb39420,0x2588080e532da0,0x356a38c2403040,0x2588684e532c00],[20531,20527,20519,20515,2,24583,29,25,300,45,37,21,9,816,940,33,648,17,49,41,932,13,432,1052,928,1040,544,5,1172,1176,788,1416,1180,1548,424,1444,1436,664],[0x6112b2a80168c4839831200119,0x1b44c5a928398a408035000170,0x5b58a4a0c71102019435400191,0x329ab18820424ec2142fc00225,0x6356a399282146208035600264,0x1354762d064946408032c002c4,0x3090b1a80169d2c2142fc00a05,0x6188a3b50958ca208035600a84,0x629ab290204886839831201019,0x5a04a4b4e66048019435401049,0x6090b1a80169cc92902f801109,0x629ab18820418e92902f801111,0x1a8ec5b509114c408035001888]),
(0x7c3980868c0c0660cde,[0x21265142703480,0x10ea3146913500,0x11474946613500,0x20c93942a03480,0x4405a8a3498e0,0x148819cca489a0],[20523,20519,20515,20511,18,10,2,20503,21,37,25,812,1436,1576,41,664,33,1316,1312,13,24591,160,29,1200,648,5],[0x6b168524c70806229033e00035,0x62d49398a44346208033c00115,0x23168524c7080432b433e00485,0x4a0cd595841882051c34800581]),
(0x3014b878013035860f1c,[0x18e44a0050b580,0x18872b02903500,0x21253b064134c0,0x18872a0090b580,0x20a923067134c0,0x18e44b02503500,0x4405a8a3498e0],[20531,20519,20515,20511,20507,25,37,20503,21,1436,29,45,532,17,1,49,1548,552,1296,1540,5,176,928,256,33,24,1196,804,24591,288,680,1032,13,8],[0x1356a4a0e62906c00433c00095,0x6356a4a0e62906208034200145,0x2a464105ab030ea32032a00194,0x1356a39928214011b033c00225,0x2a4646ac41600c83a832a00261]),
(0x1c0166198033c6180cde,[0x4405a8a3498e0],[16435,20519,1456,932,26,18,684,29,10,2,5,21,152,45,49,24591,13,37,688,41,944,24619,33,1176],[0x6b16a4a062080e629035e00405,0x4a1ac5a8e62906208036000700,0x6b16a4a0a4188e608036200904,0x6b0c85a420208a33a831c01015,0x52ca3391ac124203202a001051,0x3b54b33128080622901b201803,0x6b0a75a0620808951832601805,0x4b507214625b02032824c01811,0x4a98b6a0a43986208025601830]),
(0x71ce3bf1f8000001df8,[0x20ed018a220c20,0x190029c2413460,0x20e3118812b400,0x4405a8a3498e0],[20515,30,26,24599,18,14,46,2,6,38,33,24587,21,9,49,41,28723,1324,664,280,1572],[0x618a838820525a41ac21c001c9,0x4a0eb618ad20d4208025400248,0x51ccc59489189a102025600249,0x4a0eb618ad5106208023800258,0x620eb4b4c520d42080238002c8,0x4ad88398ad104041a825400841,0x4ad88398ad1040a20c23800843,0x53167314890810313425600849,0x62d283b4c5104041a8238008c1,0x6b16a49cc82906208036400a40,0x4ad87418ad104041a824e00a41,0x49d0b618ad20d4208024e00a48,0x6b16a4a0e62906208036600ac0,0x531a9414831040732c25a00e01,0x5250c694833996208025a01a08,0x1b58b508204a0e629036801e00]),
(0x1501e0500070771c1df8,[0x4405a8a3498e0],[16435,16427,1200,296,6,2,14,18,24599,9,21,49,41,20527,37,29,24611,33,25,24607,45,768],[0x3990d5b12a2906208036600540,0x3b5884a9662906208025e00980,0x6b107525662906208025e00a40,0x3b50662d492906208036601280]),
(0x15306187c033610321e,[0x564600c969ca0,0x110b0082931d40,0x253ac8d49980,0x16c214e969820],[16435,20527,20519,1068,164,2,5,37,1312,29,896,33,784,536,9,20507,25,432,17,49,45,272,21,176,556],[0x1a4e412d8d329050802fa01920,0x4b16d50c452190708035a01980,0x4354b62462398a40801e801c20,0x4358b4a8e6188a40801f601d00]),
(0x953061878033610321e,[0x5653018969c80,0x40b4918d394c0,0x4405a8a3498e0,0x2b491863b4a0],[16411,20531,1328,1432,152,2,5,25,896,37,552,29,9,432,13,1164,45,17,41,33,1068,49,408,24599,284,21,420,1048],[0x6354b49462399040802fa00854,0x6b16a4a0e62906208036a00950,0x5316d48c452190708035a009c0]),
(0x943181990cc36100cde,[0x1d6d004491b0c0,0x1d606998910c20,0x4405a8a3498e0,0x9ab28ccc39100,0x316740c2503440,0x8683ac8c299a0],[16435,20527,20511,20507,1328,2,10,412,13,5,21,41,168,49,29,688,33,432,17,45,25,536,37,176,1172,1068,932,1440],[0x3354b41c62624202142fe010a1,0x490a64316d10c2051c34c01901,0x231ab49d05328620801f001d00]),
(0x90f019e130cc060331e,[0x10a662c020a0e0,0x10a83ac2d01980,0x1d66188892b1a0],[16411,20531,1328,1432,664,18,10,21,424,25,13,2,5,45,24583,49,37,29,932,41,33,408,1068,1440,1552],[0x3354b41ca4188204b0318002c1,0x6354b41c62080a44982fe00845]),
(0x1503018790cb01e78cc0,[0x156c310491b4e0,0x158b49c6613480,0x204b324a3610e0,0x156c31c491b480,0x10a71acc24b580],[16435,20527,20519,1068,944,18,676,21,2,37,10,13,20495,5,29,800,176,41,25,648,1152,45,49],[0x4354b624e6290201881ea01c80]),
(0x15431801f038c671b300,[0xd8b48826034e0,0xd6c30829034e0,0xc4c31c2d02d20,0x4405a8a3498e0,0xd8b48826680e0,0xc4b49c0d09980,0x86b49c2d030c0],[20531,20527,20519,1068,10,420,2,37,5,13,20487,384,25,800,688,49,408,1160,29,21,28715,1168,776,45,24607,41,812,1308,784,144,140],[0x329ab2a4883b04308031000254,0x6b16a4a0e62906208036c00650,0x1358b5250731483080222006c0,0x4194b624ed214620801e201c80]),
(0x1433019e130c0061b31e,[0x148c6ac27020c0,0x18eb6b06512480,0x4405a8a3498e0,0x118b094c8381a0,0x1d6c19889289a0],[20531,20527,20519,1068,26,932,18,10,2,21,29,664,33,416,5,45,1032,13,28715,49,41,37,912,1152,24583,1176,1040],[0x5b58a105283986501035800055,0x2a8e822c626998908031800914,0x2ad4c23420188e64a020e00930,0x29d48591a61882062431801241,0x2a96c690620812839820e012c0,0x4354b624e6080a41881ec01c00])]

set_option maxRecDepth 9999 in
private def da_13_5 : Ds := [
(0xfc3981980303061b31e,[0x24c86946a11c80,0x1d2d118ab22060,0x148a3a40d09900,0x250519c8d508c0,0x212729066129a0,0x4405a8a3498e0,0x1cc91888d2ad00,0x1d2668cab22040],[20519,34,20511,26,18,20503,10,2,37,24591,21,13,912,1192,45,29,144,1432,5,1312,1408,41,664,1544,940],[0x62d076a862080a449830e00145,0x6296d188203990929020000704,0x4314939820290625b431a008c1,0x42989080625b4e6290142008d0,0x5356c4a020398622901f801700]),
(0x19431801f03cc671b300,[0x58d4006412ca0,0x302d10ca740160,0x96d38c29030c0,0x2c6d600e830820,0x58b2806413500,0xd6c30829034e0,0x3162404653b400,0x4405a8a3498e0,0x58b2a0441b400,0x2c4d030e830c20,0x3162400e51b420,0x5806a06412ca0,0x2d803882643460,0xc4662ce14b400,0xd6269c29030c0],[20531,20527,20495,10,2,20487,13,5,24615,136,17,1068,144,21,512,688,420,1432,33,49,24607,45,1172,784,29,384,41,25,1312,1160,37,1564],[0x6356a4a0e62906208036c00550,0x5b1aa21ca84982018836c006a0,0x298831356c3a0204a835a00941,0x290c342da76092a08035a010a4,0x2ad262350c51c2018830001980,0x4354b624e6290620801f201c80,0x429ab21d25330201881f201d00]),
(0x2503018790cb01e78cc0,[0x102540cea58040,0x35841892b384a0],[16435,20519,20503,18,20495,10,2,21,24583,37,13,5,41,24623,29,1328,25,688,648,24611,1152,45,24607,49,33,432,164],[0x399ac5a9282906208036e00940,0x48ce412d460818d4142fa01085,0x224a6431475b42010c34c01211,0x3358b525072902018822401680,0x4354b624e6290201881ea01c80]),
(0x254301999c02c6100cde,[0xc4532d8d49c80,0xdab494e433040,0x4405a8a3498e0,0x19a722c2302040,0x25ac2142202860,0x258a19404089a0],[20531,20519,20511,548,10,2,20495,13,17,784,25,5,768,24583,29,776,33,45,420,152,412,1040,432,164,408,1296,21,37,1152,24623,41,684,49,1428],[0x3048702da8514434b030600055,0x3256d50ca2230203a035a00151,0x3354b41c20214434b030600215,0x3b4cb6212a2902018820400243,0x12d0a610e61952d00435400245,0x6356a4a0e62902018836a00251,0x514e822da66246208031800530,0x314831352a5b0203a035a00611,0xb58b5240641ca418822400630,0x414e922dac518620801f000930,0x810932daa61ca418822400950,0x220e92ad866a8620801e4009a0,0x4354b624a4398620801f000c30,0x5358b320a43a46208031800d10,0x42c896154d3982018835c0108c,0x231ab325053a8620801e401c20]),
(0x2c0c787983030061b31e,[0x18ed10ca923100,0x250b38c0d09840,0x250d10c2702cc0,0x4405a8a3498e0,0x1ccc48c8d2a040],[20519,34,20511,26,18,24599,10,2,37,160,5,21,24627,29,1176,912,1152,45,13,24591,49,928,1416,1324,41,1576,144,1544],[0x6b16a188204a0e629037000015,0x635630814941c8611435a00055,0x62da3524201148641c35a00115,0x32cea634a4424620802e0001d0,0x31d6a2918d080624242e000341,0x42d893982029062534148003c1,0x43169080e653462290148003d0,0x3316a18820424ed21437000415,0x5a98d29020188e64a020e00c0c,0x5b14d080a44a0e618820e0140c,0x5358b39928188a40801ee0180c]),
(0x450e009eb3231983200,[0x232b0cd11d60,0x4405a8a3498e0,0x16260c8669420],[16435,16431,16391,2,20511,1196,5,512,45,432,49,13,796,41,37,24619,29,25,24611,24599,21,20491,17,9],[]),
(0x4cd1e1f8c3cc000001e,[0x4083956d51880,0x18ad11c0c09060,0x102540cea58040],[16415,26,16407,18,20487,2,21,24627,29,1040,5,10,24591,944,24623,33,28715,45],[]),
(0x940e009eac3c0700cc0,[0xc412b0cd01d60,0x110b0082931d40],[16435,16431,16399,10,20511,1196,13,548,49,45,176,2,5,41,29,796,17,24619,21,24611],[]),
(0x3800e00e6bc3c066001e,[0x148c10c2d02ce0,0x102540cea58040,0x10ad0046612d80],[16435,16407,18,20527,1072,928,21,172,2,29,25,10,33,24591,1544,28715,13,49,45,432],[]),
(0x301d804c09878ce001f8,[0x8065052b2a1a0,0x4405a8a3498e0,0x15ab4888119800,0x8012990953560],[16431,16411,22,20523,1556,1072,25,532,14,45,41,296,9,6,17,1436,2,29,24615,1408,28703,552],[]),
(0xa80b060e408030c1df8,[0x809620ed59820,0x204b324a3610e0,0x483858d32d20,0x44b3312d3a000,0x44c4acc041da0],[16435,16431,16423,1328,808,556,37,14,33,25,1060,9,49,20511,17,6,20491,21,668],[]),
(0x160233c00f8780e001f8,[0x412992a431a0,0x18aa6886123000,0x4405a8a3498e0],[16435,16427,1456,296,6,2,22,768,25,9,14,24595,49,41,1068,796,276,28711,24607],[]),
(0x78233e00f8180e001f8,[0x4023158d4a900,0x8012992a621a0,0x4405a8a3498e0],[16427,16411,22,20531,1044,1440,25,296,6,2,9,29,560,14,33,28711,24607,37,17,532],[]),
(0x1882c003ed8780e39c00,[0x106c004cd3ac40,0x106c104c03b560,0x110b0082931d40],[16435,16431,16403,14,20491,6,2,17,9,24615,944,29,512,816,32811,24611,49,45],[]),
(0x2c001fbf0f8070e38000,[0x10ac41c460b460,0x10ac008e133460,0x102540cea58040,0x158431c480b460],[16435,16407,18,14,20491,6,2,21,26,24607,32815,33,28715,1040,37,49,29],[]),
(0x2882c003ed8780e39c00,[0x106c004cd3ac40,0x4405a8a3498e0],[16435,16403,14,20527,1328,268,17,6,2,9,24615,816,29,384,676,25,24611,49,45,24607,41,37,33],[]),
(0x1fdc7f1e7070e000000,[0x18a41896153400,0xc02424c723420,0x4405a8a3498e0],[16399,10,6,2,20507,22,18,42,13,32815,24615,34,25,30],[]),
(0x99e3c30f9860c0001f8,[0x82d481063aca0,0x8206acc82a4e0,0x4405a8a3498e0,0x8206a5063aca0,0x80942cad31c20],[20515,30,20507,22,14,24595,6,2,9,284,33,276,25,28723,1036,17,1024,780,45,24623,532,28715,540,768],[0x2b58b5106941cc208037200660,0x2ad4d6250419cc208037201980]),
(0x1600f00cf780730001f8,[0x40c1192559da0,0x4405a8a3498e0,0x14cc3846243400],[16435,16411,22,20527,916,560,25,14,29,28715,37,276,9,6,17,45,41,2,24615,49,300],[]),
(0x1c00f01ce780730001f8,[0x18ac080821b4e0,0x4405a8a3498e0],[16435,16411,22,20527,1044,1184,25,560,14,37,9,6,17,300,45,2,33,32811,49,29,20511,276],[]),
(0x20c0c613f6c13c098c00,[0x86c20500334e0,0x110b0082931d40,0x304d384c940c00],[16435,16399,10,20511,20499,1328,13,136,2,5,49,25,816,24623,21,45,24615,41,24611,37,172,33,29,17],[]),
(0xce09fdf007c00e38000,[0x10a3088e04b500,0x102540cea58040],[16407,18,14,20515,20491,6,2,21,26,24607,9,24627,32815,37,1324,49,45,33],[]),
(0x845064c18027b03e198,[0x1d6a285a243000,0x110b0082931d40],[16435,16431,16427,20511,20503,552,41,45,304,49,5,24615,1052,164,21,9,1,33,24603,40,29,25,928],[]),
(0x1031064c18027b03e1d8,[0x4ec101696a8a0,0x4a259d2a6b000,0x110b0082931d40,0xe2615496ac20],[16435,16431,20523,1200,20511,548,49,2,5,20487,37,17,33,24611,812,25,24587,41,29,21,9],[]),
(0x3045064c18027b03e198,[0x4e0609495b4a0,0x4074956c53440,0x4a259d8a4b400,0x4074894c5b4a0,0x4405a8a3498e0,0x4455352b600e0,0x4074b56c51440],[20531,20527,20523,1200,20511,548,45,41,176,5,37,49,29,664,268,21,1,9,36,1052,812,424,1156,1540,1428,16,1288,512,24603,1568,1412,1284],[0x308e4181ab4854543033a000c9,0x31c6222d216280d41433a00134,0x8105330696acea11031000c11,0x990502c896b0ea10c31000d80,0xa0062a5ac19d641283100120c,0xa0c02a5ab21d8312831001260]),
(0x3441064c18027b03e1d8,[0x4e5101696a980,0x4e2281496ad80,0x4a25812a634e0,0x4074b1425b4a0,0x31a9388c019420,0x476858b2a540,0x4405a8a3498e0,0x40760965525a0],[20531,20527,432,684,2,172,5,1292,45,41,788,21,296,164,49,1168,29,1052,20511,37,392,9,28691,424,928,1152],[0x6b16a4a0e62906208037400213,0x31d2228d0d5316408034400234,0xb526028e56110b18836c00d80]),
(0x3840060c18027b03e1d8,[0x4074ad8d11540,0x4405a8a3498e0,0x352b104c021540,0x4071156c525a0],[16431,16427,16423,20531,1072,676,37,45,816,41,432,5,940,2,168,33,17,29,28691,49,256,25,21],[]),
(0x2a30c0c18027a03c1f8,[0x4405a8a3498e0,0x352c088c021540,0x47628a15a5a0,0x416b0a93ad40],[16435,16427,16423,20527,1068,676,37,41,812,49,404,9,6,304,13,33,29,17,2,25,45],[0x6b16a4a0e62906208037601610]),
(0x9830c0c18027b03e1f8,[0x445601276a960,0x4405a8a3498e0,0x8070a8ac5a5a0],[16435,16427,20527,812,304,6,2,41,9,14,28691,25,936,45,17,1548,21,560,29],[]),
(0x7833010f180730c61f8,[0x82901d866aca0,0x827481656b0c0,0x4403156763520,0x8206956961cc0,0x4405a8a3498e0],[20531,20527,20519,1068,22,800,14,25,6,2,9,304,1052,1316,940,49,45,32787,37,29,1300],[0x6b16a4a0e6290620803780002b,0x62928398ab69062080376002a8]),
(0x21e30010f1867f0001f8,[0x18ab488811b400,0x4405a8a3498e0,0x49694e162cc0],[16431,16411,22,20519,1068,276,25,6,2,9,14,28691,41,1316,49,37,940,45,17],[]),
(0x25030c0c18027b03e1f8,[0x807530ad5a420,0x4405a8a3498e0,0x827680ac5a540,0x80c284ed52d20],[16435,16427,16423,20511,804,296,6,2,9,14,41,37,28691,17,1308,29,24623,33,560],[])]

set_option maxRecDepth 9999 in
private def da_13_6 : Ds := [
(0x2814a84e18023981b31c,[0x4e4581896a8a0,0x4eb215496b000,0x1489384cb6b000,0x169384446a8a0,0x102540cea58040,0x40551c8c4b560,0x14874818b33420,0x1674954413420],[20531,20527,20523,20519,548,428,49,41,17,16,5,176,1,256,37,29,21,45,664,928,1436,24611,1284,1328,684,1164,164,1168,940,1556,8,544,1052,1540],[0x110ea614c84ac6d0042b400095,0x1b14d12ce8024a40982fc00191,0x2a98458ced088c80242a2008e0,0x21c6c105a04196a49434200a0a]),
(0x2830a84e18023981b31e,[0x4eb215496b000,0x4ab61d2a69000,0x1d8a2810b69020,0x4ac5808a6a4e0,0x4405a8a3498e0,0x308d384ca41400],[20531,20527,816,940,10,2,20487,5,49,1280,664,41,45,544,164,1052,1040,29,20519,17,788,168,28687,684,21,1576,548,1436,1560,1428,1288,1160],[]),
(0x2890a84e18023981a31e,[0x4eb201496b0a0,0x4e4581896a8a0,0x4e06954962c80,0x4e5511a95b000,0x1d845850532800,0x4074958b53480,0x25ab2146011820,0x3565188060a920,0x11ac284c742400,0x40b234e553120],[20531,20527,816,940,2,20487,5,1280,664,45,41,49,420,1168,1436,1040,29,1164,176,20499,21,17,164,544,1052,276,1288,548,1560,788],[0x6b16a4a0e62906208037a001a4,0x1b14d12ce8324a40802fe001b0,0x1892c694e43290b0802f2008a4]),
(0x2850e0499800f601bec0,[0x40748d4d62c40,0x46b6004a49da0,0x46069d6a48980,0x4036ad893a840,0x40758d8d52440,0x92d1848732c00,0x4405a8a3498e0,0x25ab1888029820,0x31aa19ca141800],[20531,20527,816,1324,2,168,25,5,1152,37,1048,45,428,9,284,29,164,272,13,552,17,776,49,1548,688,796,936,904,1536,41,33,804,1556],[0x3b5466212b188a40802d6000cc,0x1a90221dab331250801f20024c,0x315471a48b6b10208033600268,0x62d4d195264104708032800303,0x4b0a33116d5204708037800590,0x2ad4d1b126410470803280090c,0x3a8441952d62d0608033e00a28,0x1b12b21da2329050801f000c03,0x281814a88258da831c35801029,0x335074a98b290620801f601248]),
(0xf0281d800f0c6183fc0,[0x4076090d32860,0x6139948609a0,0x46069d48608c0,0x4405a8a3498e0,0x29ac080832a040,0x6a38448619a0,0x31aa188802ac20],[20531,20527,20523,940,26,18,2,10,29,1048,33,428,5,41,176,49,13,28711,45,424,1416,28695,37,1456,1432,1288],[0x6b16a4a0e62906208037c00055,0x3a8cb63528290201881f800503,0x6ad88524e6290620801b40060c,0x52d886a4e6290620801b401203,0x3adaa61928290620801f80180c]),
(0x240f06067c0306778300,[0xc4d2a54143000,0x4405a8a3498e0],[16399,10,20531,20519,20515,688,13,2,20487,49,5,33,29,24623,21,940,45,25,17,1316,41,37,28699,1192],[]),
(0x8a10a487800fe061ec0,[0x2d23600a751820,0x2d876810351820,0x31a25848751800],[16435,16431,20523,20511,20507,2,152,41,5,49,45,552,25,428,21,33,17,652,1052,24615,29,37,13],[0x6296d4a0e430ca208037401940]),
(0x20a50a487800fe061ac0,[0x4074b56c19840,0x23334e512d20,0xc025b52a094e0,0x9a938d8122800,0x1dab1054043060,0x4405a8a3498e0,0x34aa02d0721860,0x2b48ce5309a0,0x6b4b4e6088a0,0x34cc0250221420,0x35874890351020,0x695b44629c20,0x295b46511cc0,0x1dab1054343000,0x34e3105495b000],[20531,20527,1200,1324,20511,676,45,37,21,176,13,41,49,9,772,1,424,29,25,5,28,17,532,272,928,896,1288,256,1448,812,1564,1048,1164,296,412,1300,136],[0x234cb51d282b04300431e00095,0x22d4d3306541c0910431e00185,0x2b48641d4c4ac430803120021c,0x81a641d4c5a4821942fc00229,0x4898500d0b0a8c469c35800234,0x99a041d4b624622142fe00243,0x98b5212168ce62143120042c,0xb58b52500398a41882f20048c,0x81066a44c59c8a1942fe00829,0x99006a44b61c6a2142fc00843,0x2990d22c6961c2a10031200982,0x494026288158da831c358009c0,0xb58b02928398a418837e00d80,0xad4d61887024682882f201086,0x2d4260ccd0a089394312010c2,0xac0d618874286928837e01214,0x3298b68464381222a033a01e00]),
(0x10b241e001fe038fcc00,[0x11030056a6b040,0x2a410e26b060,0x102868c0b62840,0x40a40ce463440,0x40d208e362900,0xc4a410a06ac20,0x4405a8a3498e0,0x110010daa62c20],[20531,20527,20523,20515,10,2,20495,49,45,808,13,156,5,896,1184,1060,1424,41,176,1304,21,648,33,552,1416,1552],[0x531a958c85404c70081fc00305,0x5356941c662142013037400451,0x52da941c861944c08037400454]),
(0x30a10a487800fe061ec0,[0x40938ccd62c40,0x40c19ccd4ac40,0x25a6104ac20c00,0x4074b16d19840,0x31674850251800,0x4036256d39840,0x31a61050921c00,0x5a938cc262c00,0x1dab1050353000,0xdab104a752400,0x3566384ac40c00,0x34cb485032b000,0x34cb604a742400,0x35661850929c00,0x1ccc1850222c00],[20531,20527,20519,1324,2,20487,5,768,25,45,296,49,41,17,37,21,520,33,1052,652,1568,1172,944,172,9,420,13,1432,29,136],[0x11c644954c42da60802f20021c,0x6b16a4a0e62906208038000229,0x6b16a4a0e6290620803820022c,0x120a9330675a88d08037e00234,0x10cea231055a4cd08037e0042c,0x1b58b52502398a40802f40048c,0x110ea1acc56250d08037e00584,0x1298b694e3411260802f20060c,0x4b088594ca10ced08035600843,0x1358b52123290e608031000c88,0x124643a1ac2ad460802f201094,0x118a942c876286d08037e01114,0x6a56a61466410e208038001181,0x6a56a61466410e208038201184,0x1a0462a5ac3ad440802f401214,0x124643a1ac2ad4608031001250,0x1358b52123290e60802f201484]),
(0x34810a487800fe063ec0,[0x274b16269860,0x40938ccc6ac40,0x31220808769860,0x2c68ce232d20,0x409388c35b580,0xce2005496ad80,0x4405a8a3498e0],[20531,20527,560,428,2,172,5,768,1296,45,25,49,296,676,37,1564,29,928,20519,520,1408,1432,28707,13,1052,1172,136],[0x3b58b328640812241433c00185,0x3a480184cc52da241433c00225,0x494c03850c52c4468c33000229,0x4898b428e6080a468c33001181]),
(0x1708787fcc306718000,[0x868284cc39000,0x4051898d4a080,0xc48284cd39000,0xc48204ed31400,0xda2004c53a080],[20531,20515,20503,1428,10,2,160,13,45,21,20495,49,648,5,536,17,37,1564,404,1424,33,412,1536,25,1072,1556,29,1192,1316,904,1024],[0x290e86354b324620802240005c,0x22cea2a5066b020188348000ac,0x4358b298625102049c33e00611,0x3356849c622914c0802d600834,0x1b58b50928398a40802f600a30,0x6b16a4a0e62902018837e010a1,0x49d06530855b46208035001103]),
(0x38800a087800fe063ec0,[0x25a25808351820,0x2da74850351800,0x236b16749840,0x4405a8a3498e0],[16431,16423,20531,1072,420,560,37,45,172,2,41,5,20523,816,25,33,21,17,20511,13,28695,49,20491],[0x3158d5a9232204708037800a60]),
(0x4550ac87800ae063e80,[0xce1689895a800,0x46c024e6589a0,0x1c625a828031a0,0xc276b04a02560,0x110b0082931d40,0x41234e61a120,0xc2261c0a4ada0,0x2daa0b0a3418e0],[20531,20527,20523,20519,1068,420,45,33,29,1,944,24595,5,9,41,896,49,13,172,37,296,1296,772,136,1560,25,32,1172,1052,12,1328,1292,812,424,1572,1420],[0x2356651d2c2a040184320000c3,0x410a7030695844a69832e00126,0x20865031aa3ad0930433200143,0x694886004b484663a833400226,0xb58b52500398a41882fa0048c,0x3356c51d242a0611003200060c,0x4312b089a51a8e031035800614,0x98eb234684944c02837c00630,0xb1206888b40caa39831200843,0xa8cd02ce21a0ac22431200981,0x2002a330674144d4ac32000982,0x1982c12d2051da5410332009c0,0x42d20399ac0a88228c32e010d0,0x904a5806931cad4302fa0120a,0x6a56c428e0098a320833401490,0x3040a610474146d4ac32001608,0x30ca2591015012d61c35801620]),
(0x4990ac878009e062680,[0x110b0082931d40,0x34234092a014e0,0x5a9388a032060],[16395,16391,20531,1456,812,1288,9,424,5,37,552,13,16,29,1,900,45,25,33,20519,21,20515],[0x80ad3a1632292c30832800126,0x215691058d020e650c33400186,0x215a86004b0a46651c33400226]),
(0x6050ac87800ee063e80,[0x110b0082931d40,0x31261b48b28820],[16435,20527,20523,20519,36,1024,49,432,45,5,25,768,41,13,152,37,9,17,304,21,24607,1,560,29,12],[0x634e4104cb0290548c33a002a0,0x334e41058b0290548c33a010d0,0x130654914d42c0709830601214,0x130a34914b4340139830601242,0x358b52501398a41882fc0140c,0x62cc53912d4280308838001414,0x1a58b428e6080a468833001430,0x356c52506384a32082fc0180a,0x62ca63912a4340118838001842,0x1a56c428e0098ad20833001860,0x4316a688091942439834201c08,0xb4663912a42d8510037401c20]),
(0x7410ac87800f4063e80,[0x4405a8a3498e0],[16415,20531,688,412,284,29,788,25,1432,5,45,520,9,17,172,1,41,13,20523,33,20519,49,28707,48,896,1572,1164],[0x300ea115ac22c2940c1e600095,0x30147115ab2302848c1e6000c3,0x334871058a02d0928c33c000d1,0x3952b184066288d40833400186,0x816c291a81a849398378001d0,0x6894b3058401c692a033a00308,0x3098b015a7228694041e60048c,0x4112b10586028a768c33000494,0x6b16a4a0e62906208038400590,0x3096c015aa21c684841e60088a,0x411691058a018ad38c330008c2,0x6b14b4a0e429861100384009c0,0x3094b6858401c692a033c00c88,0x950a011ab1b0c938837800d80,0x698e41058b0290548c33a01101,0xb58b52408398a418838601220]),
(0x8d10ac87800fe062e80,[0x31676850051860,0x1d8a00d62405a0,0xc2259c0a4b1a0,0x30e142c66029a0,0x4405a8a3498e0,0x9a938ca122800,0x29a819cac20960,0x22334643b120,0xcec1016953420,0x1d8d1854242c00,0xc2d3b12a10160,0x1c6152c0813580,0x2d8a3346538500],[20531,20527,20523,20511,20507,424,13,41,9,284,25,1,49,136,45,5,16,37,1048,928,29,48,896,684,1420,552,1412,28,1576,420,1560,33,812,1428,768,816,1292,1536],[0x2012c1ac25418ed1282a200186,0x2a12208dac5a8c039033c00226,0x6256d194264100a11c32800388,0xb58b52500398a418830c0048c,0x10a71a0ca605696883200082a,0x180ca58828214ed4b02f800a0a,0x344940d6a0b0c721432001091,0x1a58d12ce82902a0182f801181,0x490e0184cc5a9a241433c01510,0x29d4d60c443202b0242a201608]),
(0x1152864063c337f58000,[0x14835854c13400,0x14646054b13400,0x40d28d644b040,0xad5844919180,0x4a06ac6911180,0x104d2854b30c00,0x4405a8a3498e0,0x40b1158d48c80,0x40d291834ac40,0xc4d2854c41000,0xa16b04920d60,0xac205a958860],[20531,20527,20503,20499,2,20487,5,9,1072,416,33,256,41,17,25,13,812,280,164,1300,21,136,49,1548,24615,1424,45,432,936,1556,37,1308],[0x531a9590a8198470801fe00207,0x21d432adac424c208034400498,0x428491b58b310e5080336004a8,0x409491ad8d31c85080336004b0,0x22dac298ea1a44808013c00c30,0x2356c2a8e61892808013c01428,0x19d246156833542080310018a0,0x1a0a7219496b16208036c01a80,0x4b58b520e6290620801ae01c20,0x2ad8d1a08a124e608037801c80]),
(0x10510ac87800fe063e80,[0xce2605496ac00,0x122605a721860,0x4405a8a3498e0,0x34263b12800d60],[16435,20527,20519,20511,676,28,37,13,25,512,45,432,5,29,172,21,1,17,24619,49,768,48,41,9,33,1072,688,296,944,928,1172,136],[0x5b0c53912d4280308838001181,0x5b1aa4a0e62144308038001228]),
(0x16410ac87800fc063e80,[0x293898430da0,0x46d624e658800,0x58d188c75a400,0x416a4e619180,0x58068cc74ac40,0x4033304b3a5a0,0x121688c761060,0x4606b0e612d20,0x4405a8a3498e0],[20531,20527,20519,940,688,156,37,29,17,9,304,1052,5,45,25,520,1,16,424,49,13,420,1164,1544,772,1556,536,896,24619,1580,1412,512,296,676,1432],[0x256240d8d0a8c439415c000c3,0x499443958d42c0208c1fc000d1,0x30d8112d27501a829033200143,0x4b58b428e6080a418833200183,0x6356a4a0e629062080384001d0,0xa00649d8d52c441941de00215,0x495611a807619a820833400309,0x5356c424e0098a32083340030a,0x50da91150c590e608037c0042c,0xb58b52500398a418830e0048c,0x3814b115a6231230a01e60060c,0x49d643158d428401841fc008c2,0x6248a6a0e62ac43004384009c0,0x4b56c428e0098a320833401105,0x515611a407619a820833401106,0x3a544194cd5b0020a01e601224,0x38d84494cd5a8404041e601228,0x958722408599aa18830e01260,0x3898b015a6228694041e60140c,0x3316d524e42a06110037c01620,0xa56641d8d5008228c1de0180a]),
(0x7410e487800f4063cc0,[0x4405a8a3498e0,0x86d0048c51d20,0x40d10cc959d80],[16415,20531,688,412,10,2,156,17,25,13,5,788,29,1328,41,1176,45,33,1436,21,548,49,1288,520,1408,768],[0x354b430e60a48510c33400185,0x291ac5a92839862080388001d0,0x1ace8129ac3242029038800d80,0x2b58b524883986208038a01220]),
(0x8d10e487800fe062cc0,[0x40c10ccd5a4e0,0x31676850351800,0x1d8b1850253400,0x30eb0814640da0,0x31674850351800,0x9a938c812a800,0x4074b56361840,0x316d00503518e0],[20531,20527,20523,20511,2,20487,41,5,768,424,25,17,9,284,21,29,45,13,37,684,33,256,1328,136,524,49,1052,1292,1288,432,24615,1448,296,1428,1408,1324,172],[0x490a641d4c6ac43004312000a5,0x1b4c241d4b4b0a408031800243,0x6a56c19845410ea08032800388,0x1b58b52502398a40803160048c,0x3a4602844c520c45b4320008a1,0x1358b52123290c708030a00c84,0x2a96d4a0e430c4c08037401150,0x62daa4a0e62146208038201418,0x58d262a04d51d8408034c01488]),
(0x113281c600f3c7f98000,[0x148c1856d48800,0x148b0898d48060,0x4405a8a3498e0,0xc4d290c152c00],[20531,20527,20503,18,10,20495,2,49,776,13,176,5,33,21,41,1024,45,160,25,24619,37,1168,29,936,676,1416,136,1536],[0x624c70ac0a6a06229033200095,0x2910a4b56c3986208031a0044c,0x121491adac080c721433600485,0x2a08a4b16d3982018831a00503,0x6b16a4a0e62906208038c0084c,0x6ad8a498e82902018838c01103,0x5b5893a1462906208038801c80]),
(0x10710e487800fe063cc0,[0x4095b04d19cc0,0x30c142d27015a0,0x273306812560,0x30cb684a742400,0x31666850929c00,0x19894142402da0,0x2d872a02a019a0,0x295b04519cc0],[20531,20527,20519,1324,10,2,20487,45,5,768,25,33,17,424,41,37,21,676,29,49,1564,936,13,152,172,1052,1200,1448,928,536,784,944,1572,1408,1172,1288,1160,904,520,136],[0x2b58b524883986208038c00270,0xb12601d6d4286229038c00d80,0x5b0c53912d4286208038201184,0x5b1aa4a0e62146208038201224,0x5952a621a431c2018835001260,0x59487699894282018835001980])]

set_option maxRecDepth 9999 in
private def da_13_7 : Ds := [
(0x10e243e001fe030f9c00,[0x4485018369c80,0x44a400e46b060,0x8011918d3a140,0x4405a8a3498e0,0x40a691823a060,0x82020d8a3b500],[20531,20523,1456,20515,14,6,2,20491,808,49,9,556,896,29,1184,1420,41,25,652,33,17],[]),
(0x240f181870cc0198331e,[0x14816250d028e0,0xe558528219a0,0x276916532120,0x4405a8a3498e0,0x24e56b02a01880,0x19ab49c6113000],[20531,20519,20515,944,18,10,2,416,5,21,49,688,25,24623,37,804,1564,29,152,768,1552,45,1316,776,940,672,1024,33,816],[0x1140342cc44b14169c35800095,0x1106032d0569d414b035800215,0x4358621c690814b11437e00245,0x429ac3acc9188a40801b400e80,0x424cc19c8d1154b08037e01094,0xb58a5812839862290314012c0]),
(0x10d10e4878033998201e,[0x4095b0ad21cc0,0x4093958d32c80,0x407330ad22560,0x40b214cd624e0,0x2d874850551800,0x35251882a01880,0x352c10c28010c0,0x30c95806743420],[20531,20527,20519,1324,2,20487,5,768,25,9,33,37,41,45,1052,936,13,49,29,17,676,21,432,152,144,524,1428,812,1564,776,1200,280,1172,912,1572],[0x2906c3244d41d6a08037e00264,0x1018b521213986d21431200825,0x61123399a55a90208037a00864,0x188ea231053352b08037e00c24,0x1b58b12928398a408038e00d80,0x11d2852d86005a321431201089,0x2b488599893a86208037a01098,0x1990c228ed1156908037e01188,0x2a049330672354b08037e01218]),
(0x2512a499800fc01bec0,[0x4676004a6a560,0x2d4c384a343400,0x46c3812a68960,0x4405a8a3498e0,0x46c3812a13560],[16435,20527,20523,20519,548,432,2,5,176,49,41,37,33,25,780,17,540,1072,24587,684,45,9,29,908,13,552],[0x131a34954b410e60802fa01848,0x1b52c12ce4414ca08030801908]),
(0x3512a499800f401bec0,[0x46c3812a68960,0x2d4c6850329c00,0x4405a8a3498e0],[16415,20531,1200,676,412,2,156,29,5,41,788,17,1280,25,33,45,21,552,1420,49,37,9,24611,24587,13,1296],[0x129a33158b220e908030e000cc,0x20c456b0ea4ad0608037e001c8,0x129a33158b220e90802fe008c8,0x1b52c12ce4414ca08030a00988]),
(0x5212a4998007e01bec0,[0x4e3601696a840,0x1d636050232800,0xed1056950d80,0x9a9384cc20c00,0x4e3601a912960,0x2d4d384a343000],[16435,20527,20523,20519,420,688,2,41,5,20487,33,560,9,21,45,1036,13,49,25,304,944,29,1456,28699,1200,684,1052,1428,904],[0x3a1432b0496acc408033601490]),
(0x5a12a4998007e019ec0,[0x4ec181496ac40,0x187485435b440,0xdab104a0424e0,0x102540cea58040,0x4ec181495b440],[16399,20531,560,1296,1164,2,140,13,5,37,268,21,45,680,33,1428,9,17,41,24611,20511,29,1572,1052],[]),
(0x12a24c6001fe00efdc00,[0x8814014b68d80,0x9001858a5b480,0x1012096a6b060,0x8880046b6a980,0x8085056463460,0x5001118a5b460,0x4445a1401b580,0x4405a8a3498e0],[20531,20527,20523,20515,6,2,20491,9,808,416,41,1280,684,13,20499,912,33,1184],[]),
(0x8852a499800fe01bac0,[0x46061d2a68960,0x2d4061ca36a020,0x4405a8a3498e0,0x40351c4c4b560,0xc4d09ccb4b000,0x46069c4a4b160],[16435,20527,20523,20511,20495,552,41,5,49,176,24599,9,17,29,20,1,13,25,272,816,37,21,45,1456,560,40,1420],[]),
(0x24c306067c00f6778300,[0x40560c8d5a440,0x2560c895b440,0xc4c2a5413b400,0x4a010d6c23520,0x4056256323440,0xd82485453b400,0x86c2854b3a400,0x256096923460,0xa910c8c6ac20],[20531,20519,20503,816,10,404,2,13,5,176,1044,648,21,172,412,37,1536,536,49,904,1316,24623,41,17,1192],[]),
(0x154298418330f7f78000,[0xd82005246aca0,0x4a01894b69180,0x2558d4c23440,0xc4c205255b400,0x4a01b14b23440,0x4405a8a3498e0],[20531,20527,20503,812,10,2,20495,13,536,1160,168,1280,21,24619,5,45,17,49,944,1044,400,1060],[]),
(0x10512a491800fe01bec0,[0x46259d2a6b000,0x4e2601496ac60,0x28283980560960,0x4071b44c52560],[16435,20527,20523,1200,816,2,168,5,37,49,280,25,688,904,1052,45,41,17,13,9,1072,176,676],[0x3a5066904b2a86c0801f6010c8]),
(0x14512a491800be01bec0,[0x4ec101696a860,0x4e2601496ac60,0x46b1018a6a4e0,0x28283980560960,0x46d3ad2a13000],[16395,20531,688,1428,1160,2,136,9,5,41,1068,21,928,45,13,20523,33,24603,29,1564],[0x49cca6904b4146c080202000cc,0x498ed52c644144c0802020018c]),
(0xd02e04608333186331e,[0x407594c453580,0x4072918d52cc0,0x4075914d330a0,0x4405a8a3498e0,0xe50b0cb6a880],[16435,20527,20523,808,432,10,18,21,688,2,49,1048,41,29,172,45,5,1544,24615,20511,1052],[]),
(0xd4298418230f7f78000,[0x46c2156a68800,0x4446006a6aca0,0x102540cea58040,0x404608a353560,0x4a01894b69180],[16403,20531,944,400,10,2,144,13,1308,1160,37,20527,21,1296,45,5,680,28707,41],[]),
(0x2862c003f8760c0ffc00,[0x9011818b69c80,0x8870806c6ad00,0x88141d6c68c00,0x4405a8a3498e0],[20531,20527,20515,30,22,812,14,6,2,304,1164,9,49,540,17,33,1308,45,556],[]),
(0x114281c18333c7f78000,[0xc4c205654b400,0xc4b0918d480a0,0xc4c6956149000,0x98b08ce4480a0,0xc4c215215b400,0x4056b14222060,0x86c201255b420],[16435,20527,20503,20499,1072,10,2,160,5,45,13,20495,37,17,944,25,536,49,784,21,41],[]),
(0x113281c60c3f0180331e,[0x148c31d216ac00,0x148b09d8d480c0,0x1c266154b03480,0x4405a8a3498e0],[16411,20531,1072,1432,940,18,664,21,10,25,2,5,160,45,13,28687,676,29,24619,1168,49,37],[]),
(0x2862038f0677ffe00000,[0x8012198d51460,0x41315436b080,0x18a3608815b400,0x4403158353480,0x4405a8a3498e0,0x4403114563460],[20531,20507,22,20499,14,30,6,2,9,20491,17,1164,32803,49,1428,41,24619,816,296,25],[]),
(0x30c081d800fcc6183fc0,[0x867005666a980,0x40c189076a8c0,0xc4131d4c6ac00,0xc0d11c2b530c0,0x4405a8a3498e0,0xc2269c0b530c0],[20531,20527,1072,940,26,18,10,2,5,428,29,20487,1416,1024,32791,41,1312,13,1200,424,1288],[0x32567291ac4282300838400055,0x5958d1a0202284939837801015,0x6ad893a0a4518620803880101c,0x615ab50d262204708037801054]),
(0x10a20a487800fe061ec0,[0x56c181a2324e0,0x102540cea58040,0x2d23600a751820],[16435,16431,16423,20511,676,304,37,49,1068,45,420,29,33,560,13,21,25,784,5,136,2,17,152],[]),
(0x160318087800fe063fc0,[0x46b480463b580,0x58b180c76a440,0x46b4b0e668800,0x4405a8a3498e0],[16435,16423,20527,1068,432,10,37,164,2,13,18,5,25,28695,1544,21,24619,24607,804,49],[]),
(0x23c08199ff00c0003fc0,[0xc403992d62c20,0x4405a8a3498e0,0x4023998d4a060],[16415,26,20527,20515,1196,1316,29,408,10,13,18,49,33,28695,5,2,20487,45,21],[]),
(0x28c0c44718027a1381f8,[0x80561d6d4a820,0x40a488ed61560,0x8075958d52420,0x4405a8a3498e0,0x4406958b51d20,0x4406a8ac4ace0],[20531,20527,432,1324,6,2,20491,9,13,1164,45,804,668,20511,29,404,37,412,304,17,49,292,1064,1536,41,33,21,816,1152],[0x3a96c691282986208037600590,0x3b58b518a84906208037600930,0x20ccd2a18a4ace208022200a30,0x215a61ad2a620e208022201580]),
(0xa830c10f408730ffc00,[0x449600e46ac60,0x106c0054d42440,0x44c481633b480,0x4405a8a3498e0],[16435,20527,20519,816,1068,14,6,2,292,45,9,676,1328,24607,1408,25,20499,29,41,17],[]),
(0xa633010f0087c0c61f8,[0x82c4816569cc0,0x102540cea58040,0x29608e56acc0,0x18ac4850053440],[16423,20531,1456,1068,292,6,2,33,24619,9,24607,45,672,49,14,25,28691,17,29],[]),
(0x330087c610fc06183fc0,[0xc4a081066b0e0,0xc4a604e033500,0xc223990d60140,0x2250da6620e0,0x4405a8a3498e0],[20531,20523,1200,1064,26,932,18,2,6,10,13,20495,672,29,33,1432,432],[]),
(0x3180c3c318760c0c61f8,[0x540120cc2b4e0,0x21870888a1b400,0x20ec508811b400,0x82a600c72b500,0x25073088128c00],[20531,20523,1200,1064,30,22,2,6,14,804,9,540,33,25,276,49,41,17],[]),
(0x18830c10f408730ffc00,[0x80120d6d3b120,0x980205693b460,0x449600e46ac60,0x110b0082931d40],[16435,20527,20519,1072,932,14,544,45,17,6,2,33,9,20491,28715,1068,1036,28699],[]),
(0x18633010f0087c0c61f8,[0x82c4816569cc0,0x82c498e55b400,0x25073088128c00,0x2c499623b4a0],[16423,20531,1072,932,800,22,14,25,540,29,9,6,2,17,20491,1068],[]),
(0x30e083d8107387ff8000,[0x14640896d4a800,0x80128d0d62880,0x8205158443460,0x10650812a5b040,0x1483509614b400,0x1483089205b540],[20523,20503,18,14,26,6,2,20491,21,32799,9,24627,49,45,33,41,304,1540],[]),
(0x24832010f1887c0c61f8,[0x4456256669c00,0x82c280e96acc0,0x4405a8a3498e0,0x925384cb6b000],[16435,20527,1328,300,6,2,14,9,552,25,20519,41,28707,560,800,20511,45,37],[]),
(0x24a32010f1887c0c41f8,[0x44c280e96acc0,0x826380a96ad80,0x45619613b520,0x4405a8a3498e0],[16407,20531,560,1172,276,6,2,9,20527,1300,20511,37,45,808,412,41,1048],[])]

set_option maxRecDepth 9999 in
private def da_13_8 : Ds := [
(0x380067a60f0cf0003fc0,[0x1ccc188a123400,0x2a60c464b4e0,0x25073088128c00],[16435,16415,26,20523,1072,1184,29,664,18,41,10,6,420,21,2,49,13],[]),
(0xc41607000f60607bfc0,[0x46a3896c6a000,0x4405a8a3498e0,0x467509006ad80,0x298d088a332c00],[16435,16431,16427,20515,816,920,49,45,684,29,552,33,13,424,32807,10,21,17,2,20487,41,25],[]),
(0x2c0067be0f00f0003fc0,[0x30e6188a123400,0xc26509ac3a400,0x25073088128c00],[16435,16415,26,20495,10,6,2,29,18,28695,13,21,1152,1060,1328,45],[]),
(0x1181607002758303e1f8,[0x827580a86a980,0x40b430ad51c40,0x80b385482b580,0x110b0082931d40],[16435,16431,20523,944,556,14,33,6,2,284,9,28711,20515,37,28699,49,41],[]),
(0x1301606000f70607bfc0,[0x86b4014c69c20,0x82b3818a6a060,0x102540cea58040,0x44760d486ac00],[16435,16431,16427,1200,424,10,6,2,13,932,18,684,21,49,20515],[]),
(0x2441607000f60607bfc0,[0x868605676a800,0x44c401436ace0,0x4405a8a3498e0],[16435,16427,20527,1200,424,10,6,2,13,20515,688,808,21,544,17,20511],[]),
(0x2c00607000f70607bfc0,[0x86c401416ace0,0x86b6010169d40,0x4405a8a3498e0,0xc0d405823a960],[16435,16431,944,1324,1180,424,10,6,2,688,24611,808,18,21,13],[]),
(0xe3df87e00000007bfc0,[0xc4142560534e0,0x4405a8a3498e0,0x212d08ca221c00],[16423,34,30,20495,10,6,2,42,37,28719,1576,5,540,25,22,28699,49],[]),
(0xe02c04c0076730c61f8,[0x446601a53a960,0x4025b4ec518a0,0x4405a8a3498e0],[16435,16431,20523,1196,932,560,14,49,25,22,804,41,29,300,9,6,17,32803,45,37,2],[]),
(0x10c2c0418931fc0fbc00,[0x4e010c8b53580,0x86c201216ace0,0x4405a8a3498e0,0x2460d4269d60],[16435,16431,20511,812,684,176,2,5,49,45,412,10,24619,1160,13,37,33,1424,656,168],[]),
(0x278103bcf980000c61f8,[0x8013992d61500,0x18a8489613b400,0x4405a8a3498e0],[16419,30,20507,22,20491,6,2,33,14,9,28691,17,24627,540,45,24623,32811,25],[]),
(0x3060c04c0876730c61f8,[0x8c75858a69400,0x8202996753580,0x4405a8a3498e0,0x807305456ad80,0x801331475b4a0],[16431,20531,1072,812,22,14,6,2,300,9,32787,1052,49,20523,37,24615,25,20511],[]),
(0x8a24c4c087e700c41f8,[0x8e10194b6b0a0,0x8c1381aa59580,0x806504ac5b4e0,0x102540cea58040,0x4475994563400],[16435,16415,20527,1068,796,6,2,20491,29,9,668,560,49,404,13,21,20523,33,296],[]),
(0x150246460c3b3006331e,[0x10ac38161499a0,0x275954433580,0x102540cea58040,0x15643052763400],[16435,16415,20527,1068,176,2,29,668,18,21,10,13,25,28687,49,5,24619,45,168,37],[]),
(0x26623030fe70000c61f8,[0x8c13a18b69400,0x8e13150c5b400,0x44760165434c0,0x102540cea58040],[16419,30,20527,20507,22,1300,33,300,6,2,25,14,540,41,24627],[]),
(0x3c000f9c0e0e03effc00,[0xd440812c6a040,0xc444298968020,0x4405a8a3498e0],[20531,20523,38,34,1440,26,22,41,944,14,10,6,560,2],[]),
(0x1c036001e30cf6183fc0,[0x4e20312b69860,0x44331d696b000,0x23389865b520,0x4405a8a3498e0],[16435,20527,20519,688,18,26,20511,29,45,1304,6,2,292,9,428],[]),
(0x18c36001f00cf6183fc0,[0x44331d696b000,0xc066082d4ace0,0xc011358959cc0,0x4405a8a3498e0],[16423,20531,1072,420,10,6,2,20527,13,18,32791,428,26,1304,20511],[]),
(0x2c021c20e3fc07ff8000,[0x10654058d50040,0x106c004ad52040,0x102540cea58040,0x148c409411b400],[16435,20515,944,26,672,18,14,21,6,2,20491,9,45,24623,41,24619],[]),
(0x23c0079feffff0000000,[0x188710cad58020,0xc023142d610e0,0x4405a8a3498e0],[20511,26,22,18,20495,10,6,2,24627,49,13,24623,36907,38,34,29,45],[]),
(0x128228e1c0135800f0c,[0x204b324a3610e0,0x256c0a8a020da0,0x2d8a2b4e341120,0x31655208249da0],[16435,16431,16427,16423,20515,548,37,49,424,45,17,944,21,664,20507,41,33,20491,29],[0xb58b52500398a418834001e00]),
(0x5c61e064cb01983e00,[0x4405a8a3498e0,0x9a30816651100,0x19a30058251d00,0x21a3081825a4c0,0xd065b42a00980],[20531,20527,20523,20519,2,164,41,5,896,49,512,45,384,25,796,29,13,272,9,1288,140,1568,33,28695,1440,21,17,1560,1152,37,1072,1444,1564,1548,1196,1420],[0x189aa620c43aca90801e400017,0x6b16a4a0e6290620803400002b,0x1b44a62169398a40801e4000c3,0x4b58b398825150308034000164,0x1b5425a588398a40801e400303,0x1b58b12149398a40801e20044c,0x130c83a54d20d6508032800464,0x1b56c52448398a40801e20090c,0x13106534e920d6508032800924,0x4b58b520e62906208033e00c0c,0x3b4c3595424118908037400c14,0x135486256720cc508037800c30,0x1adac524c4388a80801e201148,0x121865346521d6908032801160,0x4b1ab5208229c6608033e01448,0x129a86246522cc7080378014a0,0x399a35948942982080374014c0,0x4b16d2094829c6608033e01908,0x1290d1958922cc708037801a20,0x3986d225654298208037401b00,0x4358b4a8c7188a408034401c08,0x120c362d47225a508037601c20]),
(0x15478660438c064321c,[0x18803b50a09440,0x24535022acc0,0x15064b42703080,0x20a14b40b31180,0x5065b4aa23000,0x11a6414e112400,0x4405a8a3498e0,0x20255b4c920180],[20531,20483,944,1408,1068,1308,29,1,45,1184,33,37,9,808,17,516,280,25,688,21,916,41,800,5,168,1172,1280,1568,20,912,1412,1284,1304,1168,144,640,28687,13,1048,1416,1328,1196,40,1160],[0x6ad8a494022202638c32e0001a,0x6994c009254102b19c32e00029,0x80cc509a51a4eb4101e800055,0x980a62169214ed10c1e8000f0,0x680ca4a1672142c10c32e00148,0xb5405a588290e61881e800330,0x998b0214910ced2141e800443,0xb56c52408188e62901e800903,0x98872a5636b10a00838400a0c,0xadaa614c2220e048c1e801122,0xa8e458ca96350610038401488]),
(0x130078660438c066331e,[0x4405a8a3498e0,0x26621446aca0,0x10a6620e06a420,0x2081634ab32400],[16435,20527,20519,20515,20503,18,45,21,10,912,176,5,2,37,13,432,41,29,24603,33,25,49,688,1048,1544],[0x620ca4b5672902018833001015]),
(0x283260219c030611b2c6,[0x284ad83395a0,0x4405a8a3498e0,0x2853067595a0],[16391,2,20531,20527,20523,1068,5,1192,45,33,49,420,17,20511,9,25,21,24603,29,13,24599,41,37,24595,24587],[]),
(0x6484ad073041c06321c,[0x14cb20588501a0,0x18ac08149591a0,0x110b0082931d40,0x14ca09188581a0,0x14c45a8080b1a0,0x18a05b0890a9a0,0x18a162c89029a0,0x34873050911400,0x35072906012820,0x18ab00589511a0,0x14c152c88031a0,0x35273006413020,0x354c21460120c0,0x3480514ec120c0,0x358a01864124a0,0x3404618ea124a0,0x35432218759440,0x35830256751840,0x356c428c249460],[20531,20527,20523,20519,552,272,37,17,9,1,172,45,5,33,1028,48,29,21,49,25,41,804,688,640,20,24607,1444,1440,1304,1160,1032,808,1544,672,540,28,536,1556,784,1548,1292],[0x20803334e15312b41431e00458,0x4b16a689010106539835400470,0x2910d3312050ceb08831e004d0,0xb0c40146d4292259c38200530,0xb54961163118a041c36a00862,0xb0861146d42d2051c38000922,0xad47289286b06021838000a42,0x1c86688682856953031e01029,0x4a96c135000986539035401061,0x2b5046192a008eb08c31e010a1,0xa967281286b06231038201241]),
(0x45e864868cc06183e00,[0x5ab180864a0e0,0x28283980560960],[16391,2,20527,20519,20515,940,5,1308,33,13,37,804,552,25,49,41,1576,45,9,17,432,29,28695,21],[]),
(0xb0f019e130cc000331e,[0x4405a8a3498e0,0x18ed004441a4a0],[16415,26,20527,20503,18,20487,2,29,45,5,1280,13,10,24591,21,49,41,24627,33,24615,37,688],[]),
(0x280e1e2070cb01ff8000,[0x106a01449605a0,0x102540cea58040],[16407,18,20531,20523,20519,1072,21,912,37,10,416,5,2,41,25,49,20487,29,45,33,13,28719,424],[]),
(0x1141285070c439903fc0,[0x358b188e12a000,0x110b0082931d40],[16435,16431,20515,20511,20495,10,29,13,540,33,2,172,5,17,49,21,24619,37,41,25,24615,24603,45,1072],[]),
(0x11412a519034c8703ec0,[0x4405a8a3498e0,0x5ab10d4c41800,0x3582580e34a020],[16435,20527,20515,20511,20495,2,20487,29,5,9,33,304,24619,17,13,45,37,1200,21,688,41,25,24603,49,1072,176,256,1448,928,160,136],[0x134e322d095158608038201184,0x6b16a4a0e62906208039001888]),
(0x11452a519034c8703e80,[0xc413b0cb025a0,0x2d0c034a33a820,0x102540cea58040,0x8663a424031a0,0x2a1196440da0,0x216502984385a0,0x1d894146412da0,0x2d013b143015a0,0x40b10d4c419a0],[20531,20527,20515,20511,20499,176,49,5,33,9,428,17,1,12,13,45,24599,29,25,260,21,41,37,160,412,136,256,304,44,1568,1172,284,912,904,8,24619,1072,928,32,1052,1040,1420,1540,1024,940,680,676,1436,908,1028],[0x2b1a8525641882031c3540008d,0x11c2950164195a861838000095,0x2b58a42d24188c708035400107,0x104ea4ac04195866a038000115,0x11da41a1695142061838000191,0x134e322d095158608038000194,0x6b16a4a0e62906208039200889,0x2b02418168509a931c35400981,0x6ad8951d062902018839201106,0x2858322c08508c76a435401184,0x9d265898a180a82343900180a])]

set_option maxRecDepth 9999 in
private def da_13_9 : Ds := [
(0x19021e3013c03679801e,[0x148a40c2d03040,0x102540cea58040,0x31a82156338040],[16435,20523,1456,1068,424,10,18,2,13,172,45,29,49,5,20503,21,28711,25,432,41,33,24607,37,176,672,1288],[0x391685152c0804333437e01085,0x6996851d2c1882029038e01901,0x2196541d2c5346208031801910,0xa1805256d398a418831a01980]),
(0x180e78201f00c061b31e,[0x1ccc2906d12900,0x10aa61c020a0c0],[16427,20531,1456,1068,424,10,26,18,21,20511,41,2,13,5,29,20503,45,49,33,688,928,1048],[0x4b5885a8e62906208039401900]),
(0x31804383ee77f3000000,[0x486008676b0a0,0x4405a8a3498e0],[16411,22,16403,14,20531,1428,25,944,17,1164,49,28715,2,20487,45,37,32803,20491,41],[]),
(0x1600738ce9f1f00c6000,[0x80c398811b4a0,0x827610c32b400,0x204b324a3610e0],[16435,16415,1456,796,22,556,14,25,17,29,28715,49,276,6,1,28711,28707],[]),
(0x140c679983f3c6180000,[0xc41290ed33000,0x4405a8a3498e0],[16391,2,20531,1280,944,26,5,24611,29,18,21,688,49,41,33,28719,28711,10,45,20495,13],[0x4a1ac5a8e62906208039600503]),
(0x1e03c00c0601f3effc00,[0x4830094b6a580,0xc82005696b140,0x106a589a14b000,0x4405a8a3498e0],[20531,46,20483,20523,38,30,22,14,10,6,2,20499,17,812,32803],[]),
(0x7c0f80fe7f0f1e00000,[0x18a4189013b400,0x46030964634a0,0x25073088128c00,0x43305855b480],[20507,22,18,20495,10,6,2,30,28707,13,1536,38,32811,428,49,33,25],[]),
(0x150198460c0801e7bfc0,[0x102540cea58040,0x80140d8a5a5a0,0x8696814c42c20,0xc0d5052262160],[16435,16419,1456,672,18,428,10,6,2,13,21,33,49,29,20523,45,25,20519,41,28703,37],[]),
(0x16004f83ef8780039c00,[0x10e3088cc2b400,0x4405a8a3498e0,0x404488ec1a1a0],[16435,16415,1456,284,6,2,22,9,24603,25,49,28715,14,20499,41,33,24615,45,17],[]),
(0x14604f90ef8e00039c00,[0x4021918d49d00,0x102540cea58040,0x827401a462460,0xc8d3894032020],[16403,14,20531,1292,304,6,2,17,41,28719,9,22,25,24603,33,896,37,45],[]),
(0xc41600e6236c780001e,[0x14cc2006b13420,0x4405a8a3498e0,0x30ad10c0a09960],[16435,16431,16411,1324,536,944,25,17,428,10,45,13,5,2,144,49,24615,640],[]),
(0x43ce6267f000061b300,[0x25073088128c00,0xc48534060a4e0,0x1a85846512480,0x18e8634451a880,0x10a8634060ace0],[20515,20511,26,20503,18,10,2,20495,29,21,13,5,144,136,664,24627,45,904,512,33,408,1200,49,384,928,912,41,37,1448],[0x6b16a4a0e62906208039800d00,0x6ad89520202906239839801300,0x1b58b50928290e608039601e00]),
(0xd014189e0c33e003300,[0x31a1188a722c00,0x4405a8a3498e0,0x2621469131a0],[16435,16411,1328,936,1432,684,25,18,5,2,16391,29,21,37,10,20495,13,49,20519,41],[]),
(0xb31e19e6303c000001e,[0x1cc92880d41060,0x18e20952d18080,0x4405a8a3498e0],[16415,26,16407,18,20519,1552,21,420,10,29,13,2,20487,28719,37,41,28715,45],[]),
(0x2cc007b66c30c19e0000,[0x148d189013a400,0x102540cea58040],[16407,18,16391,2,20515,20511,21,24627,5,1184,13,10,20495,45,25,41,33,37,24623,49,28715,29,944,1060],[]),
(0xf00e7de00f300003fc0,[0x80130d4d620e0,0x403121876a8c0,0xc48081a7530c0,0x102540cea58040],[16415,26,20531,20515,688,18,29,24619,13,10,6,408,2,1448,21],[]),
(0x1c7ff000000003effc00,[0x10025242d5a060,0x110b0082931d40],[12331,38,34,20499,14,10,6,2,41,28719,928,29,26,17],[]),
(0x1062606004fb01f83dc0,[0x4465a14068d80,0x502181aa62cc0,0x4405a8a3498e0,0x8665050c6ac00,0x436054869960],[16435,16431,20523,20515,680,6,2,20491,9,29,1184,49,21,28703,556,20507,13,400,17],[]),
(0x30c0606004fb01f83fc0,[0xd02004ca6b160,0x44b60d4869800,0x204b324a3610e0,0x80b305036b140,0x4023316d52060],[16431,16427,20531,1200,808,920,41,45,428,10,13,18,6,49,32791,29,37,20515,1184],[]),
(0x16038003ee0603effc00,[0x10600892c43560,0x483481626b100,0x10495850368180,0x4405a8a3498e0],[16435,16431,20519,940,1052,816,22,49,37,14,10,6,2,20499,1316],[]),
(0x307d80600e0e03effc00,[0xc40205485b520,0x8234256d50080,0x4405a8a3498e0,0x8208d6953500],[16431,42,20499,14,10,6,2,34,26,22,17,32799,29,24615,552,1568],[]),
(0x26030009e3f4f7f80000,[0x8650816469980,0xd82080ab690c0,0x204b324a3610e0],[16435,16431,1328,812,680,18,21,1040,45,25,20495,10,6,32807,33,32799,41],[]),
(0x320584c1801f0ebbc00,[0x40950d826ac80,0x204b324a3610e0,0x141609a919160],[16435,16431,16427,16423,1064,548,41,17,912,13,400,37,45,28699,49,304,9,28695],[]),
(0x33800f83effff0000000,[0x866004876b0a0,0x4405a8a3498e0],[16415,26,22,20499,14,10,6,2,24627,1432,45,42,17,36903],[]),
(0x18ffe0000003f7ff8000,[0x146b488816a800,0x148a5892168c00,0x4405a8a3498e0],[12331,38,20503,18,14,10,6,2,24623,1060,30,26],[]),
(0x26030013f601fc0ffc00,[0xd270808b6b040,0xc811256c69c00,0x204b324a3610e0,0x104c384036ad20],[16435,16431,20519,812,22,932,45,1052,17,14,560,49,10],[]),
(0x38001fb81c03f7ff8000,[0x4a3100896b140,0x148a6092168c00,0x102540cea58040],[16435,20523,38,1444,688,18,14,10,6,2,36899,36895,41],[]),
(0x582606003f1f7ef8000,[0x1183088056ad40,0x88a5b0a168060,0x1023029626b0a0,0x102540cea58040],[16435,16431,16427,1196,680,944,41,21,532,14,45,10,6,2,17,32803],[]),
(0x3c00601803f3f7ff8000,[0x106c508a16ac00,0x148b6094168c00,0x4405a8a3498e0],[16431,42,20531,1192,34,688,18,14,10,6,2,36895,800],[]),
(0x30003ff007f7ffe00000,[0x148a188c16b000,0xc82098056b140,0x4405a8a3498e0],[12339,20523,1200,34,30,20507,22,18,25,14,10,36911,12,128],[]),
(0x2603000fe7f7ffe00000,[0x1066004a26b160,0x4405a8a3498e0],[16435,16431,1328,38,812,22,18,14,10,6,2,36899,932],[]),
(0x7fcffbffff000000000,[0x18a4189a141c00,0x102540cea58040],[20515,30,26,22,18,14,10,6,2,41011,41007,41003],[0x6b16a4a0e629062080274001ff]),
(0x1c0099878c3cc618001e,[0x4405a8a3498e0,0x31a71882b014c0],[16435,20511,26,20503,18,10,20495,29,21,13,2,5,20487,688,24623,41,37,1316,24615,45,408,144,33,904,640],[0x6a16c4a8a41882039839801900]),
(0x10a20a1864fb31981200,[0x4c7101a458d80,0x18458445698e0,0x4405a8a3498e0],[16435,16431,16391,2,20511,5,20507,24615,49,45,384,37,33,28715,13,24611,21,20503,25,9,20499,20491,17],[]),
(0x42b0520b30c02760f0c,[0x204b324a3610e0,0x3562330a939000],[16435,20527,20523,20519,1068,49,20511,41,21,17,796,37,1,416,560,25,45,9,29,20503,20491,33,5,1440,908,772],[0x6b16a4a0e62906208039a01205,0x358b524e80986229038001241,0x358b52507304a418838001284,0x5a9a9620e61844501039a01430,0x358a5a4e81106129838001450,0x358a5a507208a6184380014a0,0x3501114ec5986a49038001805,0x3502094ec5106b49838001830,0x4086d22cc90b14029c392018c0])]

set_option maxRecDepth 9999 in
private def da_13_10 : Ds := [
(0x326849492cc021140d6,[0x4405a8a3498e0,0x3467400c1128a0,0x34064292438460,0x346a3990920800,0x34e3094c812c00,0x344740d60310a0,0x34e3598042a440,0x34ca3a4811ac00,0x340929d4b30c20,0x34642a14c30040,0x35011958750800,0x35411a18549000,0x34883298012460,0x342838183524a0,0x34ac1896409d00,0x356549c4061820,0x344662ce919480,0x34ab00589120e0,0x35854ad0711020,0x3585220235a840,0x34483118a2ac60,0x352c32c2251c80,0x348b199874a840,0x3427525662b000,0x358a2852022d00,0x352c0296821820,0x348b5304132120],[20531,20483,304,1152,1032,932,9,1,37,544,49,45,29,1424,17,25,33,812,13,41,5,1328,21,684,424,172,1200,556,1576,168,1572,548,288,32,1180,1432,24,1168,1040,1292,904],[0x9cac229265a06203437a0005c,0xb58b52507300a418837a000a3,0x81a549c665110c58837a000c9,0xa56401947195026b037a0012c,0x90083996a4b06d28837a00509,0xb083328a93b56040837a00603,0x952831da30094b23037a00650,0xa86069cc942ca261037a008a4,0x90c7400626956962837a00ac0,0x8d49598e04348c11437a01122,0xa0e35180b2092563437a01510,0x990d624ea28d6220037a01814,0xa0ca19d2d2b00412c37a01a02]),
(0x30d38518033f6060000,[0x14820b5834a800,0x204b324a3610e0,0x8646812161ca0],[16407,18,16399,10,16391,2,13,20531,21,768,49,5,1456,45,1176,41,1324,25,28707,37],[]),
(0x6c061d18330f01e0000,[0xc40215870ada0,0x102540cea58040,0x14602344a3ac20],[16415,16407,18,16399,10,20531,21,1040,13,176,29,2,5,33,20527,20523,49],[])]

set_option maxRecDepth 9999 in
private def da_14_0 : Ds := [
(0x1fc1fc3f8fe7f7ffe00000,[0x212b534c03b080],[50,46,42,38,34,30,32823,22,18,14,10,6,2,53,25,32795],[0x7314831040e6b16a4a00000007f,0xe5a928399a520c4103000200081,0xe29062081aa4a0e662c00400083,0xe29062081a941ccc5a800600087,0xd29062081cc5a9283980060008f,0xd29062081cc5a9283980040009f,0xd5a928399cc29062080002000bf,0xe525073316520c4103400400181,0xe4a0e62b584188205a800800183,0xe20c4103588398ab52400a00187,0xe20c410358b5250731400c0018f,0xe4a0e62b58b5106208000e0019f,0xe4a0e662d4520c4103400600381,0xe41cc55a924188206b000a00383,0xe398a46b1631040a4a001000387,0xe398a46b16a4a0620800120038f,0xd62d4941cc520c4103800600781,0xe5a928398a4188206b000c00783,0xe52503104073148d62c01200787,0xd62d4941cc520c4103800400f81,0xe5a8831040941cc56b000e00f83,0xd614831040b5250733800201f81,0x77358b525062906208000003f80]),
(0x60000ffe007e3f3f7ff8000,[0x82d594e430060],[12343,28719,1332,38,34,30,26,1456,18,14,10,6,2,28695,21,41,53,49,45],[0xc5b9aa4a0e62906208001401800,0xe6b168398aa20c4102401602041,0xe6b1673148a188204a001802043,0xe6b1631040a4a0e629001a02047,0xe6b1673148a4a06208001c0204f,0xe6b1673152820c4102801e020c1,0xe6b166291491882041c020020c3,0xe6b16941cc520c41028022021c1,0xe6b16a498a41882041c024021c3,0xe6b16a41cc520c41024026023c1,0xc7356a4a0e629062080028027c0]),
(0x700007df07c01f1f3effc00,[0x82020ccb2b540],[16439,28723,564,14,10,6,2,42,1576,22,26,30,34,1200,17,37,45,53,49,1664],[0xe6b16a398a448c4102002a00421,0x96b16e41cc55106208002601420,0xd6396a4a0e62906208000e01c00,0xd7316a4a0e6290620800080201f,0xd72928398a460c4102c01802021,0xe6b14918820598a441c02c02023,0xe6b149188205a0e629002e02027,0xe6b128398a45a8620800300202f,0xe6b1493148838c4102c03202061,0xe6b16a290694082039803402063,0xe6b14941cc520c4102c036020e1,0xe6b16a4a0a418820398038020e3,0xb5392861cc520c4103401c021e1,0xc7356a4a0e62906208003a023e0]),
(0x78007800f83e1f1f3effc00,[0x212b534c03b080],[20535,24627,1076,30,26,22,42,38,14,10,6,2,33,560,17,1572,1684,53,49,28719,45],[0xe6b107598a450c4102403c00221,0xe6b128594835082039803e00223,0xe6b12859cc520c4102804000261,0xe6b168398a450c4102404200621,0xd5392858c4101cc523001c01201,0xb6b14970c41018a441c03601203,0xd5b94940c4101cc523003001601,0xd6396a4a0e62906208000c01e00,0xd728c52250758c4103001a02021,0xe6b107314835882052404402023,0xb634a41a0e67292208004402027,0xd72cc5220ea48c4103002e02061,0xe6b0a41ad494082039804602063,0xe6b1283acc520c41028048020e1,0xd7316a4a0e62906208000a021e0]),
(0x7000f001f87e3f3f7ff8000,[0x212b534c03b080],[16439,24627,1204,34,30,26,42,18,14,10,6,2,37,688,21,1576,45,53,49,32815,1688],[0xe6b16a398a920c4102004a00441,0xd4b94c41cc520c4102c02601401,0xd6396a4a0e62906208004c01c00,0xd72928398ac20c4102c01e02041,0xd72d073148c1882052403202043,0xd72d491040c2906839804402047,0xe6b14941cc520c4102c04e020c1,0xe6b16a4a0e618820290050020c3,0xe6b12859cc520c41028052021c1,0xd7316a4a0e629062080054023c0]),
(0x780007c0fbc1e01f3effc00,[0x212b534c03b080],[20535,24619,38,1572,46,30,26,22,14,10,6,2,564,49,41,33,17,53,1324,32803,1684,1664],[0xe6a0ec598a450c4102405600221,0xd71cca58820614834a003e00223,0xe6a50c59cc520c4102805800261,0xe6b168398a450c4102405a00821,0xe6b169414835082039805c00823,0xe6b16941cc520c4102805e00861,0xe6b16a498a440c4101c06000a21,0xb6b1c941cc520c4102803000e01,0xa6a50c71cc55906208005201a20,0xe6b16a4a0e62906208006201e00,0xd72928398a460c4102c02002021,0xd7250731483608205a803402023,0xd71cc94082062d4520c04602027,0xd71cc52250b50c4103005002061,0xe6b16a4a0e62882020c06402063,0xe6a9283b0c520c4102c066020e1,0xb7358a4a0e629062080068021e0]),
(0x7c0003c079e0f0f01e7bfc0,[0x2928189815b800,0x801521ab20d20,0x250a0818359040],[24631,24627,46,1324,38,34,26,22,18,10,6,2,41,948,49,13,28687,1664,53,29,1572,1680],[0xe6a507330a41ad4208006a00117,0xb6a50c398a41b84102806a00311,0xe6a92c41cc520c4102c06c00331,0xe6b16a398a41a44102006e00b11,0xc729a629062081283ac04800f01,0xb6a9283b8c52306208006601910,0xc71cc52356a4a06208005001930,0xe6a92c41cc522c6208007001b10,0xe6b16a4a0e62906208007201f00,0xd7316a4a0e6290620800100200f,0xe6a928398a41b16208007402017]),
(0x603dc03801e0f0f01e7bfc0,[0xc40505895b900,0xc225258e58100,0x212b534c03b080,0x8605256863820],[20531,46,24591,10,6,2,38,34,26,22,18,13,28715,428,1696,32799,41,53,49],[0xc5b9aa4a0e6290620800720180f,0xd7316a4a0e62906208001202700]),
(0x47038001f87e3f3f7ff8000,[0x212b534c03b080],[20535,20531,1460,42,38,30,26,1072,53,18,14,10,6,2,45,33,688,49,21,1700,1560],[0xe6b107598aa20c4102407600241,0xd728e66148b188204a005e00243,0xe6b1075a8c520c41024078002c1,0xd4b9662a0ea20c4103007800641,0xd538e62a50c20c4102c02201041,0xd5b8c5220ec1882052403601043,0xd538e62ad2820c41030052010c1,0xd6396a4a0e62906208007a011c0,0xd7292861cc520c4102c02202201,0xd72d07618a41882052403602203,0xd7296941cc520c4103005202601,0xd7310732d492906208007a02e00]),
(0x6381c038003e1f1f3effc00,[0x212b534c03b080],[20531,46,24631,940,26,22,38,34,49,1332,14,10,6,2,29,41,53,17,28691,1696,1556],[0xe6a507330a458c4102807c00121,0xe6a9283b0c55882020c07e00123,0xe6a5073316520c4102808000161,0xa6a50c398a458c4103808000321,0xe6b1683a8c520c4102408200901,0xe6b169428a41882039808400903,0xe6b167328a448c4102008600921,0xe6b16a41cc520c4102408800b01,0xe6a9262910760c4102c08a01821,0xc72502080e6694835a804601823,0xd720e62916a48c4103007001861,0xe6b16a4a0e62906208008c018e0,0xd720ea4b0c520c4102c02402101,0xd71cc9430a4188205a803802103,0xe6a92c41cc520c4102c08e02301,0xd7316a4a0e62906208009002700]),
(0xfc01fc3f8fe0f0f1e00000,[0x18a4189203b820,0x212b534c03b080,0x212a31d64638a0],[20507,22,18,24615,34,30,46,42,10,6,2,28687,25,37,1172,32819,13,49,1704,53],[0xc69483525c83984102c074000f1,0xe6b16a4a0e629062080092003f0]),
(0x1f8187f0f800001f3effc00,[0x54020ccd2a440],[16427,38,28727,1060,30,26,22,46,2,6,10,14,33,28691,17,1708,49,41,53,1300],[0xe6a928398a460c4102c09400621,0xe6ad49414836082039809600623,0xc72507314836ad4208003800627,0xe6ad4941cc520c4103009800661,0xe6a9283b0c520c4102c09a006e1,0xa4b16e6a0e629062080062007e0,0xe6b168398a450c4102409c00821,0xe6b16a49cc520c4102009e00a01,0xe6b16941cc520c410280a002801,0xb7358a4a0e6290620800a203800]),
(0x3fc3fc7f9feffff0000000,[0xc223992540080],[28703,26,22,18,14,10,6,2,50,46,42,38,34,29,36919,53],[0xe6b16a4a0e629062080000000ff,0xe5a9283b4c520c410300a400101,0xe52507334a41882062c02800103,0xe4a0e62b4831040c5a803a00107,0xe20c410358b525073140a60010f,0xd4a0e62b98b5106208003a0011f,0xe5250762cc520c410340a800301,0xe4a0e65a8a4188206b005400303,0xe41cc56b0831040b52406800307,0xe62d4941cc520c410340aa00701,0xe41ccb524a4188206b007a00703,0xe52507314831040d62c09000707,0xd62d4941cc520c410380a800f01,0xe5a928398a4188206b004c00f03,0xc6ad4941cc520c410380a401f01,0x87358b524e6290620800ac03f00]),
(0x307ff80000001f1f3effc00,[0x56020ccc2a840],[12335,42,28711,34,30,26,22,14,10,6,2,552,17,1712,37,32819,28691,53,49,45],[0xe6b128398a458c410280ae00c21,0xe6b14918820598a441c0b000c23,0xe6b149188205a0e62900b200c27,0xe635493148838c4102c0b000c61,0xe6354941cc520c4102c0b200ce1,0xc7356a4a0e6290620800b403000]),
(0x4c0300087de00ff01e7bfc0,[0x2c50ca223500],[16439,16435,28719,432,10,6,2,26,22,18,948,29,13,1060,28711,53,49,944,45,41,1680,1664],[0xa4b90b6b062080e629009e00700,0xa4b968634e62906208009e00b00,0xa725ac42c62080e629009e00d00,0xa7258d5a0e62906208009e00e00,0xe6b16a4a0a419c410180b601011,0x94396a6b0e6290620800ae01300,0xe635285a8a419c410180b602011,0x9721ac5a8e6290620800ae02c00,0xa7356c42462080e629002a0300f,0xc73528398a41ac410280b603011,0xe6b16a4a04101cc520c0b803013,0xe6b16a4a0a419cc20800ba03017,0xe6b14b424c520c4101c0b803031,0xe6b14b424c2080a419c0ba03071,0xa7358b4a0e62906208002a030f0]),
(0x4e03000f841e700f1e7bfc0,[0x212b534c03b080],[16435,20535,24615,820,22,18,30,10,6,2,432,25,1324,13,1444,49,53,33,37,1180,1552,1536,28707,1680],[0xe6b16a4a0e6290620800bc00a80,0xe6b16a4a0e6290620800be00c80,0xe6b16a4a0e6290620800c000e00,0xe6b16a498a41a04101c0c201011,0xe6b16a49cc5220620800c401013,0xe6b16a498a820c4101c0c601031,0xe6b16a4a0e4198410140c801091,0xe6b16a4a0e520c410180ca01281,0x83b96c6a9262906208009401380,0xd7316a390662a0410240b802011,0xa725ac5a0e6290620800b002c00,0xc6b8e8498a41a84102c0c203011,0xe6b16a49cc5220620800cc03013,0xe6b16a498a820c4101c0ce03031,0xb6b92a620e62906208005603070]),
(0x49c3000f841f800f1e7bfc0,[0x212b534c03b080],[16435,20519,24631,1076,30,22,18,804,10,6,2,25,13,432,1324,41,53,37,33,1444,1692,1536,49,1168],[0xe6b16a49cc5220620800d000a10,0xe6b16a49cc5220620800d200c10,0xc4b96a6a0e6290620800c000e00,0xe6b16a4a0e520c410180d401081,0xe6b16a4a0e2080c520c0d601083,0xe6b16a4a0e4198410140d801091,0xe6b16a49cc520c410200da01181,0xe6b16a498a41a04101c0dc01211,0xe6b16a49cc5220620800de01213,0xe6b16a498a820c4101c0e001231,0xa4b96c6a0e62906208008a01270,0xd7316a39902080a41a40ba02081,0xa725ac5a0e6290620800b202c00,0xc6b8c74a14520c4102c0d403081,0xb6b92a620e62906208008203180]),
(0x483f00087de100f01e7bfc0,[0x580188aa22500],[16435,16423,28727,1076,1444,1324,944,26,22,18,49,33,10,6,2,29,13,53,41,28687,1552,37,1696,1152],[0xc4b9676a062080c52280bc00a01,0xe6b16a4a062080c521c0e200c01,0x95a98d720e62906208009e00e00,0xc3b50972cc5228620800bc01110,0x942d4e6b062080e62900300120f,0xc4b8c76a04102ca41a80ca01211,0xe6b16a4a04101cc520c0e401213,0xe6b16a4a0a419cc20800e601217,0xe5250d62cc520c4101c0e401231,0xa725a83996520c410300e601271,0x9735885a8e629062080030012f0,0xe5250d62cc521c620800e202110,0x96b94b43062080e62900a002500,0x95a18d728e6290620800a002c00,0x96b90b53062080e629009e03100]),
(0x4f0300063e70070771c1df8,[0x250c594e433860,0x1d861052a43800,0x1ccc5092143800,0x212b534c03b080],[16435,24631,24615,34,928,26,18,14,688,1324,29,6,2,37,1460,9,21,28683,1448,1676,1664],[0xe6b16a4a0e6188a10100e801149,0xd7316a3a483104062a00e0011c1,0xd7314b20ce9315020800e001348,0xb539ac4a0e6290620800ea013c0]),
(0x4c1f00063e70c0c071c1df8,[0x44c51d2643800,0x212c590430b8a0,0x9813992a43800,0x28cd49d000b080,0x8013992e43140],[16435,20519,34,24587,6,2,26,28703,37,18,14,9,688,21,28715,53,1688,288,1324],[0xb539ac4a0e6290620800ec01307]),
(0xe03800b811e0f0fe07bfc0,[0x212b534c03b080],[16439,16435,24623,1072,928,1332,22,18,820,53,45,10,6,2,25,37,29,28687,13,1448,49,1444,41,1680,28711],[0xe6b16a4a0e4198410140ee00211,0x83b92a5b1a62906208009c00380,0xe6b16a4a0e520c410180f000501,0xc725a851d66290620800e200a80,0x871dac5a9262906208009c00e00,0xc735283a966290620800be01180,0xc6b96a3a126290620800be02c00,0xc73528398a41a84102c0c803011,0xe6b16a4a0e5218620800f203013,0xe6b16a4a0e620c410140f403031,0x97354c5a0e62906208006003070]),
(0x5302c021c00ec7c771c1df8,[0x212b534c03b080],[20535,20531,24623,688,18,14,34,26,2,6,308,1304,53,21,49,9,940,41,1664,1548,1440,45,37,29,28711],[0xe6b16a4a0e6188a10100f600149,0xe6b16a4a0e6290620800f800540,0x9638aa31d6d20d020800d800548,0xe6b16a4a0e6290620800fa005c0,0x96390a3996d290620800da00740,0xe6354b399281040520c0f800940,0x9731455b4c7104041a00d800941,0x9731485b4e61040520c0da009c0,0xe6354b399281040520c0fa00b40,0xc5b94d399281040520c08400cc0,0xe6b16a4a0e6290620800fc00d40,0xc72daa4a0e62906208008400f00,0xc6b909080e6189652280cc01009,0xe6b16a398a4189280800fe0100b,0xe6b16a398a448c4102010001019,0xd638cb08149188e52200f201049,0x9638ea20d6d315020800e401448,0x94398d3996a1040520c096014c0,0xc73528398202914312c0cc02009,0xe6354b290e6081091881000200b,0xe6354b290e6404031240fe02019,0xd73166524202910311c0f202109,0x9731475b483104062a00e402901,0x9721ac5a8e62906208009602b00,0xb7358a4a0e62906208003e03007,0xc6b909080e6189652280c403009,0xc7354829062081693981000300b,0xc6b90a188a449cc102c10003019,0xb6b94c399281040520c03e03038]),
(0x501ec021c180c7c771c1df8,[0x212b534c03b080],[20531,20523,24631,948,26,34,18,14,6,2,1192,9,1440,53,688,45,49,37,1280,41,1688,21,1548,28683,29],[0xe6b16a4a0e6188a101010200149,0xe6b16a4a0c51040419c10400501,0xe6b16a4a0c51040720c10600503,0xe6b16a4a0a4188e101810800509,0xe6b16a41cc5104041a410a00701,0xe6b16a4a0c51040419c10c00901,0xe6b16a4a0c51040720c10e00903,0xe6b16a4a0e61040419411000941,0xe6b16a41cc5104041a411200b01,0xc3a5ae42883104062ac0d600d01,0xb531ae4a0e62906208008400f00,0xe5a9ac3152820ce208010401048,0xe5a9ac29128080c311c10801049,0xe5a9ac315283906208010601058,0xe5a9ac3150720d2208010a010c8,0x9431ae5a8e62906208004601407,0xc4b90d080a4189673280de01409,0xe6b16a398a4189280801140140b,0xe5a9ac290e64040312411401419,0x96b90c3996a1040520c04601438,0xe5a9ac3152820ce208010c02048,0xe5a9ac315283906208010e02058,0xe5a9ac3150720d22080112020c8,0xe5a9ac3992820ca208011002148,0x7735865a9281040520c038028c0,0x9731475b4c8290620800e602940,0x7619cd4a16a2906208003802b00,0xc6b8e920d0a315620800d603048,0xb6b94c399281040520c084030c0]),
(0x50c2c00787800f0f1e7bfc0,[0x40b6290369040],[20535,20531,24623,944,26,34,18,10,6,2,28687,29,680,53,49,1296,21,13,1560,1440,41,1196,45,37,948,1688,24619,1664,1536],[0xe6b16a4a0833984101411600111,0xe6b16a4a0e62904100c11800151,0xe6b16a4a0833984101411a00511,0xc5b90d4a8a43986208008600530,0xe6354b398834a04101411a00911,0xc72da8398a44a86208008600b10,0xe6b16a398a44a06208011c00c10,0x9638ea20cc55b4410200d600c11,0xe6b16a4a0e62906208011e00c30,0xe6354b4a0a43986208011c00d00,0x9731475b4c520c410200d600d01,0xe6b16a4a0a43986208012000d10,0xe6354b290e64a06208011e00f00,0xc6b8e920d0a3144102c0ce01041,0xd731683992a1882029010001043,0xd638ab20cc85244101c0f401051,0xe6b16a41cc520c41024122010c1,0xc4b8ed20cc54284102c0e401411,0x94398d290e65a86208009801430,0xc735273150a20c4102c0ce02041,0xd6390b1892a3982029010002043,0xe6354b20cc541c41024122020c1,0xd73165524c820c4101c0f402141,0xc725a7428c520c4102c0e402901,0x9721ac5a8e62906208009802b00,0xc735273150a20c4102c0c603041,0xc735492910b080623980fe03043,0xb7358a4a0e629062080058030c0,0xc7354920d073144102c122030c1])]

set_option maxRecDepth 9999 in
private def da_14_1 : Ds := [
(0x41e3800f003e1f1f3e39c00,[0x106c588c12b800,0x1183104cb2b800,0x2c589043b460,0x14ce3a08a1b120,0xd84080cb29c40,0x14cc51c881a5c0],[20531,24631,24623,1072,30,38,22,2,6,14,532,25,780,17,1564,1324,49,1444,28683,9,45,33,1664,53,41,1692,1420],[0xe6b16a498a41a0e208012400268,0xe6b168398aa4906208012600838,0xd7316730c495040522011401039,0xc5b9aa4a0e62906208012801078,0xe6b16522923120e101812a01089,0xe6b16312928398a101012c010a9,0xe6b1662a9241a0e208012e010e8,0xa7352c5a0e629062080064011e0]),
(0x49c26023841f800f1e7bfc0,[0x40b624e369040],[20531,20519,24631,1332,1444,30,1068,22,18,10,6,2,33,25,53,432,13,49,1168,1436,45,37,1576,28699,1536],[0xe6b16a4a0e41984101413000091,0xe6b16a4a0e620c41014132000b1,0xc538a7699041a44102c11a00291,0x56b16a49d041984103813200491,0xe6b16a4a0e41984101413400891,0xe6b16a49cc52206208013600990,0xe6b16a49cc52206208013800a10,0xc53907690662ac4102410600a11,0xe6b16a49cc82906208013a00a30,0xe6b16a4a0e62906208013c00a80,0xd5b8c96214520c4101c0fc00a81,0xd5b949620c521c6208012000a90,0xe6b16a4a0e62906208013e00b80,0xc4b8e8690662a84102c0e001211,0xb729a849481030e618811401213,0xd7316a398a920c4102012e01231,0x83b58b729262906208007001270,0xe6b16a49cc520c4102014001401,0xc4b54b71062080c541c12601403,0xc3b509710662a84102c12401411,0xe6b16a49cc520c4102014202401,0xa5b92d620e20808331411202403,0xe6b16a4a0e520c4101814402481,0xa6b96c4a0e62906208008e02580,0xc725a63a142080a41ac0e602881,0x871dac5a9262906208009a02980,0xb6b92a620e62906208008803400,0xc6b90a49cc520c4102c0da03401]),
(0x1c028c26001e0ff01e7bfc0,[0x212b534c03b080],[16439,20531,20527,1328,1064,948,26,45,53,18,692,49,10,6,21,2,29,9,28687,33,41,37,1060,28711,1560,1424],[0xe6b16a4a0e620c4101414600241,0xe6ad89520833984101414600411,0x9439ac5a8e62906208014800700,0xc725a852ca4398620800d200b00,0xc7352a42ce6290620800d201500,0xd6386942ce53104102811802051,0xc725a6394834284102c0d802811,0xb731a9520a43986208008602830,0xc735273150a20c4102c0d803041,0xb7358a4a0e629062080086030c0]),
(0x1862982c000e071f3effc00,[0x106b6012272820,0x106c5814272420,0x106e0052252d80,0xc8e0094b4b020,0x212b534c03b080],[20535,20531,20527,1328,552,14,30,22,6,2,45,37,1072,17,33,1164,53,25,41,49,28683,9,548,1564,1428,28699,1664,1712,1708],[0xe6b16a4a0e62906100814a000a9,0xe6b16a4a0e3118a101014c00289,0xe6ad8950c48398a101014c00429,0xa4b9ac5a0e62906208014e00618,0x9615c74106652da208013200628,0x9638a8399441ada208013200688,0xa7316540c49690c101c10200829,0xc729a9590662a0e208011200a18,0xc725a63906a4156208013400a28,0xa725ab618a83906208007e00a60,0xa72d882a5a3110c101c10201089,0xc7354b498a41a0e208011201418,0xc73527329041956208013401488,0xa7352c5a0e62906208007e01580]),
(0x14c28c26001f0fc01e7bfc0,[0x40c5a0c369040,0x40b621236a840],[20535,20531,20527,1328,1064,26,948,18,10,6,2,21,33,29,45,28687,53,49,41,13,1560,1040,684,1700,1424,1688,1072,1708],[0xe6b16a4a0e62904100c15000051,0xe6b16a4a0e620c4101415200071,0xe5a1aa4b08339841014152000d1,0xe6b16a4a0e62904100c15400251,0xe6350952ce62904100c15400451,0xc495c7334835204102c13200511,0x9429cc5b4a43986208008000530,0xe6b16a4a0c520c4101c15600601,0xb415c65348349c4103015200611,0xb735065152720c4103015200641,0xc729a53a08332c4102411000911,0xc725a852ca43986208013600930,0xc2a5a63b8835204102c13200a11,0x9521ab638a43986208008000a30,0xc735273154820c4102c13201441,0x97350c5a8e629062080080014c0,0xe6b16a4a0e62906208015801500,0xc7354b3a0c520c4102410e01501,0xc6b8a63a54820c4102c13202241,0x96b94b620e629062080080022c0,0xe6350952ce62906208015802a00,0xc6b9075a8c520c4102410e02a01,0xc6a1c53a8cb20c4102411003041,0xc6adc8524e629062080136030c0]),
(0x1c033011c07007f80e39df8,[0x1cce19169534a0,0x1cc3725656a880,0x212b534c03b080,0x18ee2154d5a460,0x18ee1a5646a8a0],[16439,20531,24623,1200,308,6,2,26,29,948,18,14,9,1304,41,936,49,45,28695,21,53,37,33,28707,1192],[0x9439ac5a8e62906208015a00700,0xd638a85a486080e31280f602049,0xd638c85a4aa1040419c11a02841,0xd639485a4e61040520c0fa028c0,0xc73507498625148102c12a03019,0x75b586729282906208006a03038]),
(0x18636003c0c1e0070e39df8,[0x106571d2662900,0xc8e2a126628e0,0x1066539882a4e0,0x106e3a126628a0,0x20ee191666a8a0,0x212b534c03b080,0x25ca1048b1b000,0x25cc588801a820,0x2dca105093b400,0x2dcd489003a820],[20535,20531,20523,1064,30,22,14,552,6,2,33,53,49,1436,41,9,17,1164,45,37,28683,1076,560,25,1692,1548,28699,1684,296],[0xc734831292831ca102c14a000a9,0xe6b16a48c48398a101015c00429,0xe6b16a4a0e3118a101015e00489,0xe6352a598a838c4101015c004a1,0xa4b9ac5a0e62906208016000618,0xe6b16a4a0e62906208016200a60,0xa7256c690662a0e208016000d80,0x8735875a9262906208006c03060]),
(0x1703c002380eb8380fc1df8,[0x1d4e1910c32ca0,0x2d4e1910d49ca0,0x212b534c03b080],[20535,20531,24623,816,1304,18,14,6,2,1192,45,33,944,29,1052,37,41,25,53,1440,28695,49,21,9,28683,1708,808,1700,928,1460,1204,1676,1548,1664,1536],[0xe6b16a4a0e6188a101016400109,0xc734c5524870816818814c0010b,0xc734c54a8e440c4102c15c00119,0xd731075a8a4188c102415e00189,0x9638ab31da8104041a8134001c1,0xb734c5524870818312014c00249,0xe6b1285a8c70808311416400409,0xc6b88a395260816818815c0040b,0xc73549314e440c4102c14c00419,0xd7316a41c850812311815e00449,0x9638c72ad0d20d42080134004c8,0xe6b16a4a0e6188a101016600509,0x7339ac5a92829062080168005c0,0xd6388a29d680812311815e00609,0xe6b16a4a0e620ca208016a00648,0x9638cd51d681040520c14400740,0xb73549314e41890103014c00889,0xd638a72290b188c102415e00909,0xe6b1285a8c71040419416a00981,0x9731ab41ca6104041a813400b01,0x9639473350b2906208014400d80,0x9731076acc520d4208013400e08,0x77192c429ab2906208016800f00,0x77354662d091040520c06e03007,0xc73528398a4189610280e803009,0xc6b88549cc80816a18812c0300b,0xc735073152450c4102c12c03019,0x77358b519282906208006e03038]),
(0x3c03c000781ef0f01e7bfc0,[0x212b534c03b080],[20535,50,28675,42,28719,34,1192,53,26,22,18,10,6,2,944,13,29,45,37,1440,432,1680,1664],[0xe4a0e66b0a41ac4102816c00111,0xe5248362c410350731414e00113,0xe524835b0c541c4103416000131,0xe4a1ac39841028a41ac16c00411,0xe5256c20c41034c541c16000413,0xe5258b20d073144103414e00431,0xe3992c428a41b44102c16800511,0xb41dae52462080c523009a00701,0xb41d496b8c52306208009a00d10,0xa4a1cd62ce62906208016e00f00,0x9639075b4c52286208013e01110,0xc734e65204102ca41a40fa01111,0xc734a452ce64a06208011e01130,0x96396d41c62080c522813e01401,0xc7354b29062080e64a011e01403,0xc73548398a41a44102c0fa01411,0xe6b16a4a0e62906208017001500,0x96396d3a062080c522813c01501,0x9638e85b4c52286208013c01510,0xa7352862c62080e62900720300f,0xe5a928398a41b4410300ea03011,0xe62c83314410350752412803013,0xc4a0e65a841039a520c0ec03017,0xe62cc520d075244103412803031,0xe6b16a4a0e62906208017203033,0xc4a16a399a520c410380ec03071,0xa7358b4a0e629062080072030f0]),
(0x601cf0260670070771c1df8,[0x25a8290eb33860,0x250d594e433860,0xcb5092c41c20,0x1cc07292243420,0x250d290ee32c60,0x250d58dc4394c0],[20527,24631,1332,1196,34,26,18,14,6,2,300,37,29,928,1576,1176,53,21,9,49,28695,45,1548,1408,1440],[0xe6b16a4a0c51040419c174001c1,0x96356a3a0623040523812a00919,0xe6b16a41cc51040920c17600b03,0xe6b16a399282906208017800b40,0x85a989315ae20ce208010600b48,0xe6b16a4a0e62906208017a00bc0,0xe6b16a398a448c4102017c01819,0x87358b524e62906208007401838,0xb7354c4a0e62906208017e024c0]),
(0x40cfc000781ef0f01e7b300,[0x148e31c0b0b140,0x250d0894e58060,0x2d4d29d0e490c0,0x40e10ca923100,0x148c59c0e0a8c0,0x40c48c8e2a040,0x296e31d2543480,0x250e10d6153400,0x9041854c32400,0x5c0188a823120,0x15c43982a03160,0x25c81896053420,0x29cb31d24434a0,0x28c06a0a922c40,0x1947011ac588a0,0x903201ac49820],[24631,24627,24623,42,34,1192,26,18,2,10,144,640,5,21,53,1440,45,37,49,944,160,1688,1672,680,1544,1560,29,13,436,1424,1152],[0xe6b1285a8e62906208018000133,0xe6b0a45a9281882039818200141,0xe6b0625a928080e629018400145,0x86b0a452d2e1882031c1820014d,0xe6b0625a928398a408018600154,0xe6b16a290203992818818200414,0xe6b16a4a062080e629018000433,0xe6b16a188a40812839818600445,0xe6b16a188e62912808018400454,0x86b14b2902031d2e188182004d4,0xe634a4080e64a0625a818000f01,0xe63420290625a8e64a018000f10,0xd638a4080e65a8624a017201033,0xe6b0620816a4a0e629018801055,0xe6b16a4a0e62906208018a010cc,0xe634a4080e65a8624a018a020cc,0xe635282916a188e608018802544,0xd7316a4a0e62906208017202f00]),
(0x3801660c380e7860c039df8,[0x20ed484821b800,0x28cd49d000b080,0x114540ccd5b8e0,0x21a70086923820,0x106a3150e3b560],[16439,20515,30,24627,1308,1192,820,22,33,14,49,17,6,2,25,28683,9,45,540,41,1196,37,1556],[0xe6b16a4a0e62906208018c02198]),
(0x300dcc186018c0c01e7bfc0,[0x250a188a123400,0x250e10ca153400,0x148a6b8c859d20,0x148a3992b435c0,0x1146494ed5b900,0x392d088ac22060,0x212d0888e28060,0x2122704a322800],[20535,20523,1588,1192,34,26,18,672,37,10,2,21,176,49,53,41,5,1408,29,45,1204,28687,1696,1168,684],[0xe6b16a08128398a418818e00055,0xe6b16a4a0e61882029019000541,0xe6b16a188204a0e629019200815,0xb539ac4a0e62906208019400c03]),
(0x2861660c3c0e6060c039df8,[0x21271048d1b800,0x20e9688811b800,0x1096886c21c20,0x106a72d063a4a0],[20535,20519,1332,1572,1064,30,22,14,6,2,540,33,17,37,28683,41,28699,53,45,9,49,25,1692,1684],[0xa4b9ac5a0e62906208019600a18]),
(0x1c030e16018007f80e39df8,[0x10a968d4772cc0,0x10a758d2e329a0,0x102b6144668120],[16439,20527,20523,1588,1200,308,6,2,53,26,45,18,14,21,680,41,28703,33,29,9],[]),
(0x186301dc03006078f039df8,[0x44d48168728e0,0x8296814872ce0,0x4023a16e53520,0x212b534c03b080],[20535,20527,20523,1588,1200,30,2,6,296,22,14,9,820,41,17,37,548,45,1708,1412,28707,1564,53],[]),
(0x1e03461300c00707f039df8,[0x110658d2d2a9c0,0x1066521ae2ad20,0x2dcd388801a820,0xc8871969534a0,0x1066521a972ca0,0x212b534c03b080,0x20895b8c728d40,0x1dca1052b43000,0x10682996e53520,0x396d0808c1a840,0x2dca10480434e0,0x2c0a0886e434e0,0x296811c6123800],[20535,20527,20523,1192,1572,22,14,6,2,556,17,45,37,41,932,1052,53,29,25,33,308,1440,1420,1280,28699,564,928,296],[0xd731283288758c41014190001a1,0xe6b16a4a0e62906100819800429,0xe6b16a4a0e3118a101019a00609,0x83b9ac5a9262906208019c00780,0xe6b16a4a0e628c4101019e00921,0xe6b16a4a0e6290620801a0009a0]),
(0x17030e16040107380e39df8,[0x148950da672ce0,0x148331dae5a540,0x212b534c03b080],[16427,20535,1588,680,18,14,26,24607,1048,49,296,53,6,28711,21,45,9,1440,2,37,29],[]),
(0x1f02f020387038380e39df8,[0x292e008ec32020,0x2cee1950d49880,0x21403a44b0b8c0,0x18ee1ad2552080,0x250e0296239820,0x250a680e232c20,0x1cc372d4542480,0x18e82ad2353880,0x212b104ed32800,0x1ccb60d2542880,0x18ea2912c42c60,0x1967020aa20d20,0x21491984b080e0,0xc85419ab600e0,0x22321aa60d20,0x26128881b120],[24631,24627,24623,34,1196,26,2,6,18,14,688,37,936,1304,29,1440,53,49,21,9,1548,1664,308,1708,24619,45,41],[0xe6b16a4a0e6188a10101a200149,0xe6b16a2912838c410181a400459,0xe6b16a41cc520d220801a6004c8,0x97314d41c83598a208018c004d8,0xe6b16a4a0c520ce20801a8005c8,0x83b16a315cd104041a412e00741,0xb539ac4a0e6290620801aa007c0,0xe6354b4a0a4080c71881a40090b,0x861d4b734c520d2208012e009c8,0xe6354b31507104041a41a600b01,0x9639aa20d071040b31418c00b03,0xe6354b315281040419c1a800b41,0xb7298d399281040520c1aa00bc0,0xa73588399692906208006e01078,0xe6b16a41cc5490620801ac01418,0xe6b16a398a448c410201ae01419,0xe6b16a4a0e6290620801b001438,0xe6b16a4a0e6290620801b2014c0,0x8735495b0e61040520c06e02107,0xe6354b315071040920c1ac02803,0xe6354b399281040520c1b002807,0xe6354b290e6081091881ae0280b,0xe6354b399281040520c1b202b00,0x87358b524e6290620801b403007,0xe6b16a398a4189210201b603009,0xe6b16a398a4189280801b80300b,0xe6354b290e6404031241b803019,0x86b96c399491040520c1b403038]),
(0x31c31c1c07000f0f1e7bfc0,[0x18a1890b3b420,0x18a188eb23420,0x14c188ad22c20,0x148661d6950100,0x20e9511a6600a0,0x823201ab61d40],[24631,50,24623,42,34,30,1200,22,18,10,6,2,37,45,808,53,25,13,432,1692,1424,424,1664,1408],[0xe52507315a41b04102c1ba00091,0xe5a928399a5230620801bc00093,0xe52507315ac20c4102c1be000b1,0xe5a928399ac290620801c0000b3,0xe41d49610662b44102c1be00191,0xe4a16a61487334620801c000193,0xb52507698ac20c410381ba001b1,0xb3998e4a1a520c4102817a00481,0xe525ac41d62080c520c1c200483,0xd399cc4a16520d4208017a00487,0xd41d8e20d462ac4102418c00491,0xc291cd0814312ce64a018000493,0xa41d8d3156920c410381a6004b1,0xc41dcd5256629062080070004f0,0xc399ae52502080a41ac1b200581,0xe525ac5a0e2080c520c1c400583,0xe4a16a10407330a41b40ec00c11,0xd62cc5104041b94941c12800c13,0xe5a8e61040c4a0a41b41aa00c31,0x6291cd4a0ec5a86208009200c70,0xb638e6290694344102817a01011,0xe6b149104083acc520c1c201013,0xd730e62906942d4208017a01017,0xc6b8e61040a4a0a41ac1b201031,0xe6b1491040b41cc520c1c401033,0xd63907315641a84102418c01091,0xc734a418961028e64a018001093,0xa63507490662ac410381a601191,0xc735073148a4ac6208007001390,0xe6b16a314883a4620801c601410,0xb63909290673344102817801411,0xb6b92a104041b10731412601413,0xc6b94b3148941c620801c601430,0xe5a9ac41d26290620801c601480,0xb4258e399a520c4102817801481,0xb4a9ae20d820810731412601483,0xb6b92c399452206208013a01490,0xb6b92c3994829062080138014b0,0xc52dae4a0e6290620801c601580,0xb4b1ae414873286208013801590,0xe5a92839982080a41b40ec03081,0xd3158b20dc20814941c12803083,0xe3996a62502080a41b41aa03181,0x6734a462d4941c6208009203380]),
(0x606181f303018078f039df8,[0x9a04054b4b8e0,0x82d581474b900,0x8013a14e4b560,0x82d5a120538e0,0x25ca2982313480,0x212b534c03b080,0x292d2180e08ca0],[20535,20523,38,24623,820,22,30,14,6,2,300,9,41,25,1280,28707,1564,53,1072,1684,28691,45,33,17],[]),
(0x5300ce383870c0c00e39df8,[0x25a8088aa23800,0x250d508a11b800,0x212b534c03b080,0x1066695693b900,0x148372d27434c0],[20535,20519,34,24619,1460,26,18,14,6,2,24599,21,9,936,37,672,1580,53,41,304,49,1304,45,1312],[0xb7312829062399a102817c02309]),
(0x1c0071d7c1f007380001df8,[0x1ccd408811b800,0x8286814772cc0,0x1163300254a1a0,0x40231d6e521a0],[16439,16415,26,24615,1460,1580,29,1048,18,14,9,28695,6,2,37,284,41,1184,33,1576],[])]

set_option maxRecDepth 9999 in
private def da_14_2 : Ds := [
(0x160303d80400f0701e7bfc0,[0x40b409a372540,0x1163300254a1a0,0x29cb004e322040,0x82858dc053520],[16439,16431,16427,1588,1072,820,22,18,41,33,13,424,10,45,6,53,25,2,28711,49,37,29],[]),
(0x3c01c1c63870c0c071c1df8,[0x54011d2d438c0,0x44a68126438e0,0x28cd49d000b080,0x44a680c871d20,0x212372c050a880,0x4403992e429a0,0x54071d2d408c0],[20535,20519,34,24619,692,18,14,26,6,2,9,24587,37,288,1152,28703,21,1560,41,308,53,1676,49,29,1664],[0x87358b39949290620801c8030c0]),
(0x38619e0f030180070e39df8,[0x254e1902612ca0,0x2d4e0088c1a420,0x18a7511036b920,0x292b6808219420,0x18857214d48ce0,0x10c34a90b395c0,0x188541d4d48dc0,0x14ce191a941d40,0x2960224450b860],[20523,38,24631,24623,820,22,30,14,6,2,25,41,28683,804,53,17,33,9,556,1564,1300,45,1420,28707,49,1684,1456,1664],[0xe6b16520c4a4a0e10181ca00629,0xe6b16941cc520c410281cc00661,0xd625c83a964198a208019c00898,0xc5b9aa4a0e6290620801ce00e18,0xc6b968398a41a9220801c401818,0xc72daa490662a0e208016002660]),
(0x580063df83e00f00007bfc0,[0xc226814772d00,0xda2004ea72160,0x1163300254a1a0,0xc0b385c26a140],[16439,16419,30,24591,10,6,2,28719,1180,820,28715,22,13,18,37],[]),
(0x1c3dfc3f800000001e7bfc0,[0x292e008c13a060,0x212b534c03b080],[16427,38,34,24591,10,6,2,46,32819,41,26,22,18,13,29,28703,1588,1708,49],[0xe6a928398a41b04102c1c800711]),
(0x71c71c1f87e3f3871c0000,[0x20ee0196252420,0x1cc05a04a0b920,0x403408a7238c0,0x82e1810539880,0x1d097182b00940,0x46284e343880,0x192808162530e0,0x19005a84c09d20,0x1cc86244b08140,0x1cc8181424b020,0x462910c38460,0x40260d0539880,0x292b019a860ce0,0x1cc81816252420,0x1065301a262420,0x19091056351c00],[24611,30,26,24587,6,2,14,18,38,42,50,33,28719,9,45,21,53,640,280,1700,688,1432,1456,1676],[0xd398a41ad4e4a1820801aa0004f,0xe6b16a4a0e6290620801d0001c7,0xe4a0e66948c189610281d200249,0xd39928608202906b5381aa003c1,0xc734a41a0e61040a4ac1b401039,0xa634410250e2906732c1b001041,0xe6b0a41a50b1040a3981d401043,0xa63441020ee20d262ac1ac01049,0xc6b8a41ad28104073281d4010c1,0xd62841039282906b3981b0010c3,0xa63483498ab104083b81ac01241,0xe6b0e65948a189210201d601249,0xc734410292b290683981b401e40,0x37358b508204a0e62901d803038,0xe5a92869483399820801da03208,0xe5a9286948361cc20801dc03218,0xe5a987308204a1a520c1dc03608,0x373528398a462d420801d803e00]),
(0x3c014cc07818f0c01e7b300,[0x40d5144e1a080,0x10ad404e232800,0x202e5112b180a0,0x10ad400ee32820,0x28ab02089305c0,0x14883ac2a038c0,0x11483940e09960],[20535,20523,1192,692,18,26,10,2,20487,21,5,1040,37,41,28723,45,13,180,28687,33,168,672,53,29],[0x9439ac5a8e6290620801de00f00]),
(0x1fcfc1f87e00f0f1e00000,[0xc412998453800,0x2311165628c0,0x148e0810339840],[20507,22,18,20495,10,6,2,46,42,28723,25,37,53,13,34,768],[]),
(0x70000fc63e70c7c771c0000,[0x82029143339a0,0x40d208e533860,0x28cd49d000b080,0x344e28ce130080],[16439,20503,18,14,20491,6,2,34,26,21,1204,28715,9,28703,29,37],[]),
(0x63000fe03e70c7c771c0000,[0x10a308920439a0,0x41694e333880,0x10a8105235b400,0xc8d5944903900],[20535,20503,18,14,20491,6,2,34,28711,21,26,9,896,45,29,268,37],[]),
(0x1e00e3ef801e7000007bfc0,[0x80341d6e6a420,0xc41481c86ace0,0x1163300254a1a0,0xc02485ae3a160],[16419,30,20535,24615,820,22,18,33,10,6,2,25,24591,13,796,1456,32819,53],[]),
(0x1f00f1f9c00e000071c1df8,[0x22399a872d20,0x44031d686b920,0x250e0094721820,0x408588674b4c0],[16423,34,24631,24619,308,6,2,26,18,14,9,28695,24607,29,292,1580,53,1304],[0xe6b16a29128188e10181e000349]),
(0x1cc1c3df818000001e7bfc0,[0x2928188a123800,0xc400a9a872d20,0x462501a872d20,0x212b534c03b080],[16423,34,20523,24631,948,26,37,1448,1580,416,10,13,18,6,28695,29,2],[]),
(0x387ff8000000001f3effc00,[0x8245258370160,0x25073088128c00,0x292e2a0061ace0],[12335,42,38,24595,14,10,6,2,32819,33,1060,30,26,17,22],[]),
(0x16026030001f700fe07bfc0,[0x86d3858072560,0xc2b634e272400,0x212b534c03b080],[16439,16435,16431,1328,428,10,6,2,49,41,936,820,25,22,13,18,24615,1044,37],[]),
(0x21826030014f5827b03e1f8,[0x9213818b734a0,0x18d2896718520,0x4076256d71440,0x4476012573560,0x409595ae61c40],[16439,16435,20527,24615,556,14,6,2,24587,17,9,53,49,560,21],[]),
(0x610c6030011f700fe063fc0,[0xc49585a071d80,0x2b48cc763840,0x2762dc249860,0x98b185a722400,0x196c4142a03880,0x16c388c920460],[16435,16431,24631,24615,1068,432,10,49,18,13,684,152,2,5,768,53,940,28715,41,29,1672],[]),
(0x60e06030014f5827b1381f8,[0x8a00a56d730e0,0x925080eb73580,0x4476152b6b800,0x527615ab70040,0x212b534c03b080],[16435,16431,20503,24631,820,532,14,49,45,6,2,308,9,17,1192,1316,1328,24607,1068,29,37],[]),
(0x61c06030011f700fe07bfc0,[0x86d604e972c00,0xc4b6818772420,0x212b534c03b080,0x82960cee6ac00],[16435,16431,24631,1332,940,1052,1200,49,45,22,18,13,816,10,6,432,2,33,1076],[]),
(0x15027030010f380771c1df8,[0x82959d80734c0,0x409589a7638c0,0x809385ae62cc0,0x102b6144668120],[16439,16431,20531,812,692,18,14,29,6,2,24587,9,28715,948,49,684,24615],[]),
(0x19027030010f380771c1df8,[0x44b481a7730c0,0x82959d80734c0,0x212b534c03b080],[16439,16431,20531,812,1304,948,45,300,6,2,9,18,14,28695,21,29,1076,28711,49,684],[]),
(0x1c027030018e380771c1df8,[0x44031d8b4b9a0,0x1163300254a1a0,0x18e25b92d02020,0x402399cb625a0],[16439,16431,20531,1200,692,18,14,45,26,24607,29,37,21,6,2,33,24587,9,1048,41,948],[]),
(0x23024c3000e78c43666331e,[0x4a66a56c71000,0x5202918b734c0,0x148b499016b800,0x525301ab73080,0x1163300254a1a0],[16439,20531,20527,24615,428,10,18,2,49,24599,13,5,24583,436,1040,21,816,37],[]),
(0x220e4c3000e78c43e06331e,[0x19212918b73400,0x148b4990173400,0x40b494e663880,0x18a97048c6ac00,0x10ae305096ac00,0x102b6144668120,0x1dcc40c020ad40,0x35c8628822a460,0x39876a8080a460],[20535,20531,20527,24615,428,10,18,2,53,49,24599,1040,176,21,5,1192,1560,29,692,896,45,1416,37,1316,1536,1588,1688],[0xb7354c31c444242019419800611]),
(0x21324c3000e78c43e60331e,[0x4a66816c71120,0x525301ab73080,0x148d3010972c20,0x2d311c562d20,0x1212158b734c0,0x526680ab71180,0x212b534c03b080],[20535,20531,20527,20507,1076,18,2,10,176,940,53,408,49,1588,5,24615,45,1316,21,33,684,37,25],[]),
(0x21c2703001a72c135860f1e,[0x52401d8b734c0,0x527201ab730c0,0x40959da663880,0x409599846b8e0,0x409591876b8c0,0x524680cb71d80,0x520719ab61c80,0x212b534c03b080,0x3582728080a460],[20535,20531,20527,24615,428,10,2,5,24583,53,49,948,1052,656,560,25,1416,37,45,29,940,17,1316,13,664,1192,800,1408],[0xe6b16a4a0e6290620801e200894,0x57348c5a928398620801e003600,0x86b1c42a56a31c2018816403803]),
(0x25827030018f380770c1df8,[0x5223818b734c0,0x4e04896c719a0,0x8e9080cc72da0,0x4466a5c05b0e0,0x82d301c762d20,0x2d31c6262d20,0x921019ab730e0,0x80131dae62560],[20535,20531,20527,24615,556,14,6,2,304,9,1068,53,1052,25,1316,940,1676,37,45,1332],[]),
(0x620c4c3000e78c43e06331e,[0x2b494e4638c0,0x18a9585ac71000,0x2da8608a721860,0x1d6c4082a03860,0x2b498e4638a0],[16431,20531,24631,24615,1068,816,18,10,2,684,5,1316,21,49,13,156,896,53,432,41,33,1688,1200],[0x7635c64a16a1882029012a01843,0xe6b16a4a0e6080a41881e401845]),
(0x61304c3000e78c43e60331e,[0xc12918d72d20,0x10ad3050972c00,0x4c02a58d5b880,0xa9585ac710c0,0x526680ab71180,0x212b534c03b080],[16431,20531,20507,24631,948,18,24599,49,10,2,5,172,45,1332,13,21,1040,1200,41,408,37,176],[]),
(0x60e07030018f380771c1df8,[0x4e9589ac71800,0x8203998972da0,0x8cb480ec73420,0x2b69d821a4c0,0x19a7005cb42440],[16431,20531,24631,1332,940,26,18,14,6,2,9,300,32791,1316,29,1328,1200],[]),
(0x1602663000f107600e39df8,[0x18ad22d2e61c60,0x14c95918773460,0xc876950972cc0,0x14cd3900962c60,0x18a959da463860,0x10e33250d5b8a0],[16439,16431,24627,940,308,6,2,22,25,24603,45,14,9,564,29,1316,1204,1036,17],[]),
(0x1a02663000f107600e39df8,[0xcc76ad2871480,0x1163315a9438e0,0x2da83100709460,0x14c95918773460],[16439,16431,20515,24627,940,1308,45,820,22,33,25,6,2,29,28683,17,1408,544,37,300],[])]

set_option maxRecDepth 9999 in
private def da_14_3 : Ds := [
(0x218241f0018f38c070c1df8,[0x44b49d0673400,0x449581a6720e0,0x4466816772120,0x212b534c03b080,0x466adc74a020],[16439,20527,1588,20515,944,816,14,564,53,33,6,2,9,24587,17,1316,24615,29,940],[]),
(0x21c244f001a72cc05860f1e,[0x2b49d0673480,0x29591a6720e0,0x1166080a9720e0,0x1d260058b73480,0x40959da643880,0x487400cd4b960,0x1d2e0118b69820,0x212b534c03b080],[20535,20527,20515,24627,944,10,2,160,5,33,428,53,1192,45,1024,28715,180,17,664,1416,37,24603,1664,29,548,1564],[0xe6b16a4a0e6290201881e600611,0xe6b16a4a0e6290201881e800641,0xe6b16a4a0e6290620801ea00845,0xe6b16a4a0e6290620801ec00885]),
(0x216241f0018f38c07101df8,[0x82b48106734e0,0x829581a7720c0,0x8eb684c872400,0x466adc74a020,0x212b534c03b080],[20535,20527,1588,20515,944,14,2,6,288,9,560,53,684,780,33,1316,29,1560,24615,45,1564,940,37],[]),
(0x238241f000cf98600ec61f8,[0x82b48105734c0,0x449581a6720a0,0x4022990e6ad20,0x212b534c03b080,0x49705056acc0],[20535,20527,1588,20515,816,22,14,6,2,288,556,53,9,24615,33,17,25,928,41,1556,45,37,1316,916,1664],[]),
(0x270250f000e78c30666331e,[0x15240818b734c0,0xc12150d72d20,0x148d5852e61800,0x29599c46a0a0,0x10a9585806b8c0,0x15240998b6b800,0x212b534c03b080],[20535,20527,24627,24615,428,10,18,2,688,1024,5,45,24583,436,53,1552,1664,21,796,28703,1312,37,25],[]),
(0x260e50f000e78c30e06331e,[0x15240058b6b8c0,0x560315093b880,0x2b499053b880,0x1489585866b800,0x2b4910c398a0,0x1489599a163800,0x15240998b6b800,0x1d0e10c2c02d40,0x16131109388a0,0x10a9581a660820],[20527,24631,24627,24615,428,10,18,2,684,21,45,156,688,53,896,5,1048,33,1316,1552,29,37,24607,25,820,1192,1312,1672],[0x83a56a639a62906208012c00893,0x57116a6b1093982018817c00943,0xe6b16a4a0e6080a41881ee00945,0x7329287358b290201881b800983]),
(0x253250f000e78c30e60331e,[0x4c02a56d43880,0x266956443920,0x15240058b734c0,0xc12150d72d20,0x10a9585806b8c0,0x29599c56a080,0x212b534c03b080,0x15243058b6b800],[20527,20507,24631,948,1176,18,10,2,1316,684,21,25,53,5,408,160,1024,1552,1064,45,37,688],[0xe6b16a4a0e6290620801f000855]),
(0x501ec0063f80383871c1df8,[0x1d26105ac43800,0x44031d4973100,0x1cc2425c163400,0x1d06101ac72420,0x1cc9601a240c20],[20531,24631,24619,948,26,34,18,14,6,2,1196,1440,37,296,9,1280,49,32791,41,944,1448,29,1692],[0xe6b16a29128188e60801f20104b]),
(0x418241f0018f38c070c1df8,[0x4e258128719a0,0x44d72ce049900,0x474052b339a0,0x1163300254a1a0,0x562381a9438c0],[16439,16431,20515,24615,684,948,45,1564,53,288,6,2,9,25,14,28691,49,788],[]),
(0x1c1cf1f9c180000071c1df8,[0x8e14256a71800,0x250e008a6228e0,0x1163300254a1a0],[16423,34,20523,24607,26,1688,296,6,2,672,53,28719,9,18,14,45,29],[]),
(0xd027030021eb0301e7bfc0,[0x8695858873400,0x2d4896372180,0x4686812273160,0x102b6144668120],[16439,16431,20531,812,436,10,6,2,41,28715,13,24615,684,18,49,33],[]),
(0x19027030021eb0301e7bfc0,[0x2268d2b73100,0x2d4896372180,0xc280352273160,0x102b6144668120],[16439,16431,20531,812,1176,948,45,684,18,33,37,1052,6,2,24587,13,49],[]),
(0x1c024c30001ef0c01e7bfc0,[0x8695858873400,0x2d4896372180,0x212b534c03b080],[16439,16431,20531,1328,436,10,6,2,41,1068,13,944,26,18,33,692,29,28711,53,49,37,940],[]),
(0x21824630024ed8c04e3e1f8,[0x8256816972180,0x4a01250d5b980,0x1056a42c5b840,0x212b534c03b080],[16439,20531,20527,20515,944,14,544,49,6,2,24587,9,17,788,25,1588,24599,45,1316,948,24615,33,37,940],[]),
(0x21624c30021ef0c01e3bdc0,[0x82c4006972da0,0x4486256070da0,0x92800dab73020,0x829581836b900,0x3560628e928900,0x5220346b72180,0x921181ab73100],[20535,20531,20527,20515,944,6,2,24587,9,816,45,408,692,33,17,1316,49,1184,37,29,940],[]),
(0x23824630030e78603039df8,[0x82d3810972d80,0x9274018b73420,0x8276816972180,0x3560628e928900,0x829581a763900],[20535,20531,20527,20515,816,22,14,6,2,916,9,564,53,304,1556,33,1676,49,300,28715,37,29,1316,1036],[]),
(0x6c0103c7878030301e7bfc0,[0x82302da972900,0x963005cd4a140,0xc4a40161725a0,0x40a48c826a160],[20535,20519,34,24623,948,26,18,10,6,2,24591,13,29,32791,37,928,1580,41],[]),
(0x63004c30021ef0c01e7bfc0,[0x86d5852873000,0x82b6818372500,0x3560628e928900,0x40818969731a0],[16431,20535,1332,1068,1576,672,18,49,45,26,944,33,13,10,6,436,41,684,2],[]),
(0x780007cf00f0781f3e39c00,[0x9602054d4b860,0x11a3104cb2b800,0x106d588c12b800,0x80b685444b860,0x40b68d4449c40,0x82b6814449c60],[20535,24623,1076,30,38,24619,22,14,6,2,556,9,308,53,1572,17,25,45,780,41,33,1456,1308],[0xa4a1c73040c68c4522c1b802039,0x26b1c101ccb5250520c1dc02078,0xa6ad2e618a41a0e208018c02207]),
(0x22c21b3000e78c73860031e,[0x526011ab730a0,0x15660046913880,0x19652046913800,0x5240198b734a0,0x18ab4906113800,0x29591a6638a0,0x1965080491b880,0x212b534c03b080],[20535,20527,20507,20503,916,10,2,180,5,53,1564,408,49,25,13,1068,45,1316,1192,37,21,28715,560,1440,436,172],[0xe6b16a4a0e6290620801f400950]),
(0x19023c30011f308f007bfc0,[0x44b60ce0725a0,0xdac3844972c00,0x44c58d2d71c00,0x1163300254a1a0],[16439,16431,16415,24627,1072,1180,29,692,18,53,10,6,21,2,24591,13,812,33],[]),
(0x22e23630014f58a701381f8,[0x522015ab730e0,0x4a20256d71d80,0x8a9004ed72d80,0x49585a5638e0,0x212b534c03b080,0x12111d8b715a0],[20527,20511,20503,24631,820,14,2,6,24587,1068,9,1556,49,532,1316,29,24615,45,25,37,300],[]),
(0x660083e3841f8070e07bfc0,[0x9630050d71d20,0xc01124ee42da0,0x82b68d093b800,0xc4b0812773500,0x212b534c03b080],[20535,20519,24623,1332,1064,30,22,18,10,6,2,804,33,13,1580,436,37],[]),
(0x45022e30018f388701c1df8,[0x8295818d718e0,0x1d6d304a91b800,0x80671d2163560,0x212b534c03b080],[16439,16431,16415,24615,1068,308,6,2,53,45,9,18,14,28695,1316,668,33,28723,25],[]),
(0x47c3000c7ce18f00007bfc0,[0x20ec188a123800,0x4024314e69c60,0x20ec5088328020],[16435,16419,30,24619,1200,1700,33,796,22,18,53,10,6,25,2,24591,13,432],[]),
(0x2c038000fbc0e01f3effc00,[0x4696808273140,0x106c489a172800,0x40d4898428d40,0xc82501816a5c0],[16439,16435,24619,1072,1184,948,26,22,53,14,10,6,2,24595,17,33,560],[]),
(0x607d803003c1e01f3effc00,[0x10620814c72560,0x44460d2b501c0,0x25073088128c00],[16435,46,24595,14,10,6,2,38,28715,1068,30,26,17,22],[]),
(0x580260107b1e7070e07bfc0,[0x86800527731a0,0x2338988725a0,0x503008ec73520,0x212b534c03b080],[16439,20531,24615,820,22,18,30,10,6,2,24591,13,24611,1328,1440],[]),
(0x5302c0063e0e383871c1df8,[0x9270050c734c0,0x8e14a1cd61800,0x921301ac720e0,0x448601a64b8e0,0x212b534c03b080],[20535,20531,24615,34,1440,26,18,14,6,2,304,37,32791,1304,29,896,308,53],[0xb7358a4a0e62906208005c03007]),
(0x50c2c0207980f0f01e7bfc0,[0x44348188729a0,0x86808149731a0,0x250d501c158c40,0x86d505c84b000,0x212b534c03b080],[20535,20531,20523,948,26,34,18,10,6,2,24591,13,1196,1440,680,53,28719,944],[]),
(0x41e38000fbc1e01f3e39c00,[0x542191ac72400,0x106c489c132800,0x1183088ca2b800,0x106c488c12b800,0x8805258d1b820,0x212b534c03b080],[20531,20499,14,24631,780,22,38,30,6,2,308,9,24619,17,304,1564,1444,532,32803],[]),
(0x49c260107f1e0070e07bfc0,[0xd02025ac71c20,0x86141d8d72400,0x212b534c03b080,0x4033898e6a500],[16423,20531,24631,1332,1060,30,22,18,10,6,2,24591,13,32795,1440,41,1328],[]),
(0x780007cf03c1e01f3effc00,[0x11420056d72460,0x82352da970080,0xd241056d72800,0x212b534c03b080],[20535,24623,42,38,1572,564,14,10,6,2,49,45,36899,30,26,22,17],[])]

set_option maxRecDepth 9999 in
private def da_14_4 : Ds := [
(0x4c0703800a6ac0c2760f1e,[0x31ab4846413800,0x102b6144668120,0x409311ae62d00,0x2dcc38c8d01440],[16439,16435,16431,24619,812,688,45,180,2,53,5,10,28687,49,41,1200,24607,37,13,560,33,1332,940,1312],[0xa7358b4a0e62906208016603803]),
(0x9807038008e98380ec1df8,[0x35cc38c4a0ac80,0x212b534c03b080,0x496b0c142dc0],[16439,16435,16431,24619,812,920,45,304,6,49,2,53,9,14,29,28691,41,17,21,24615,1076,676,1312,33],[0xb73588398a410d410241e203809,0xe6b16a4a0e6290620801f603818]),
(0x608c703800a6ac2c276431e,[0x158b50c2703840,0x10c9585ac43800,0x156c38c0a0b840,0x1126605ab43800,0x2d856882701060,0x2e224a65b100,0x8172d0549980,0x486601054b960],[20531,20527,24631,24619,812,10,2,920,5,1200,53,148,640,49,45,37,41,1052,1576,1312,13,1316,1424,28687,21,29,1680,17,1572,24599,564,25,1672],[0xb539a7424856182018819a00123,0x5635c449cc85a82018812c01813,0xb635c4308e3424aa0801e401814,0xe6b16a4a0e6290620801f801815,0xe6b16a4a0e6290620801fa0181c,0x5235c649d68628201881ca01823,0x96890c215c11814732c1f001825,0x1635c7401465a4622901f20182c,0xe6b16a4a0e6290620801fc0380c,0xa635c4395265a02018815c03810]),
(0x6070703800a6ac2c2764c1e,[0x4864816d73100,0x4890198d72d00,0xc9585ac43880,0x316e10c0a090a0,0x4046a1865b920,0x3560628e928900,0x1266050b711a0,0x316570c0a09040,0x4807198d5a500],[20531,20527,20499,24631,692,10,2,400,5,172,45,1040,1312,1432,49,25,17,176,53,1316,920,37,24603,13,1684,520,33],[0x85b9a5218401a54c09c1ea00115,0x7639a83152452c6208012c01813,0xd4890c215c152ce30181f001815,0x521d4d425c65b0620801f20181c,0xe6b16a4a0e6290620801fe02260]),
(0xf0330083c70073871c1df8,[0x82a401a7730c0,0x82850187734c0,0x820399aa63900,0x440719876a140,0x1163300254a1a0],[20535,20531,24623,1072,1184,26,932,18,14,29,6,2,9,308,1448,53,32791,49,1432,41,33],[0xd62d493990e188a40801fc0004b,0xd62d493990e20ca20801f600548,0xb7358a4a0e62906208006e03007,0xc6b8e851820189692901f20300b]),
(0x2c2982c00d98c130698f1e,[0xcc7688ac72d00,0xccd3896c71500,0xd05689cb3b0c0,0x1a9628c45a020,0x39ac484441ad40],[16439,20531,20527,24619,428,10,2,13,28679,49,45,540,24607,37,1076,17,53,532,21,1176,820,33,676,25,436],[0xb729a7625062906208019e02340,0xb7354c398a94106208019e02540,0xa7358b4a0e62906208015e0380c]),
(0x28e982c00d98c13209c31e,[0xccd3896c71500,0xcc7688ac72d00,0xd0d2998b71c40,0x3560628e928900,0x1dc51202603060,0x4042b94b61d20,0x243b92c59540,0x39652246113400,0x31c7228411b400],[20535,20531,20527,20511,1204,10,2,432,53,45,5,13,156,49,29,21,640,37,1332,33,176,172,24611,672,25,1588,920],[]),
(0x2b2862c00f1e0070638dd8,[0x256d1008a70c20,0x25626806a71020,0x256e0048a1b440,0x298e005093b440,0x14c361c825a1c0,0x18a46206d59dc0,0x188e4156c68ce0,0x146e3996c11100,0x10c36b8e92a160,0x212b534c03b080,0x18857216c1b4e0,0x39623152709060,0x9cc484aa3ac00,0x392222c2503460,0x3142438050b4e0,0x39626846c2a400,0x396d1048c32400,0x3982684eb2a800,0x398d1050b32800,0x35cb504c023120],[20535,20531,20527,20491,1076,2,1312,9,49,684,29,45,25,53,28679,13,33,816,17,21,936,41,37,5,1168,564,1560,548,1556,268,1544,1308,1688,1536],[0xe6b16a4a0e62906208020000618,0xe6ad89510662a0e208020000780,0xa5b9a71212430cac08019801824,0x3639a41292831cab08014a01860,0xa639a7125062146b08019803840]),
(0xac2982c00d90c130698f1e,[0xccd3896c71500,0xd05688eb730c0,0xd0d2898b71cc0,0x18ab40d2d71c40,0x31ae0286412020,0x102b6144668120,0x1cae40d2c21840],[20535,20531,20527,944,1308,10,2,428,29,49,13,45,28679,540,21,820,37,532,53,25,1176,1312,932,656,560,1688],[0x96b90c21d6651462080190005c0]),
(0x1a02e023023078070e39df8,[0x10c768cab73100,0xc88619653b9a0,0x102b6144668120,0xc865a0ae634e0],[16439,20531,20527,940,308,6,2,22,25,820,14,28711,33,49,41,1300,556,17,1664],[]),
(0x1862862c00c1e0070e39df8,[0x1cc4620aa1b5c0,0x150d218eb60dc0,0x212b534c03b080,0x106e3a1265a8a0,0x18a8191ae62ce0,0x398d3a045028c0,0x18a86b88c1ace0],[20535,20531,20527,1328,812,22,30,14,6,2,33,552,41,17,45,1076,49,53,25,1164,9,816,37,28683,1692,1428,1308,1420,1292],[0xd7316a4a0e629061008200000a9,0xe6ad8a4a0e62906208016201260,0x8634ee598a41a9220801c401580,0xc5b52e520e62906208016202380,0x86b1c7590662a9220801c402860]),
(0x1a82982c00b118070e39df8,[0x10cd3a16c71460,0x110d2998b71c60,0x14e44b90b1a8c0,0x394c29c440a500,0x212b534c03b080,0x1cae4112c51860],[20535,20531,20527,944,1180,14,6,2,560,17,21,45,1076,820,37,1312,33,53,25,680,49,1176,9,28683,29,556,1300,932,684,1696,1688,1536,1408],[]),
(0x220e83218319b04381e0cde,[0x148d3a14373040,0x20676956c70880,0x148d38d4863840,0x20676956c13880,0x212b534c03b080,0x20e5189cd62c80],[20535,20531,20511,1204,1072,18,2,10,420,53,49,13,680,156,1296,21,24623,1588,1700,1440,37,29,24619,812,33,1568],[]),
(0x24c283260078f0cc0618cde,[0x1ccd2898e51060,0x1ccc191ae508a0,0x298d404e933800,0x29ac484c83b800,0x148e31d035b040,0x298d400c939020],[20535,20531,24623,24619,26,936,18,10,2,53,436,1040,21,49,688,1160,13,37,45,29,41,172,33,5,1304,24615,1552,1672],[0x97350c5a8e6290620801cc034c0,0xe6b16a4a0e62906208020203803]),
(0x601c862c00f1e0070e39df8,[0x18a441d6d73060,0xc8d3152872ce0,0x18a820d8d72ce0,0x106e29d265b500,0x18a43a16e1b1a0,0x212b534c03b080],[20531,20527,24631,1332,812,22,30,14,6,2,33,1072,17,1164,24595,1556,45,32779,25,816],[0xe6b16a4a0e629061008204000a9,0xc72da5504043250311c1fc02029,0xd7316a49cc520c4102020202061,0xc7356a2a5043040311c1fc020a1]),
(0x620c83218319b04381e0cde,[0x20e510d8d72c80,0xc4d3a12472ca0,0x20677104c5b4a0,0xc4d391255b900,0x2dc96046611c00,0x102b6144668120,0x10ad3a14273060,0x398a584a921c00],[20531,20527,20511,24631,820,18,2,10,156,49,45,420,1160,13,21,24599,896,1568,53,428,1688,41,1296,29,1456,1552,1440],[0x85b5c22852301c865301ec00095]),
(0x1c284e60227c02c5860f1e,[0x256d28c2a03840,0x504680c971d60,0x88484ed33960,0x2da94046413800,0x3560628e928900],[16439,20527,20519,24627,1072,1316,10,2,5,180,53,24599,37,41,936,45,28687,33,1588,664,49,1568],[0x671d8b6a928290620801a202a03]),
(0x18e84e60227c02c586431e,[0x256568c2a03840,0x24ab50c2d03840,0x40b3212e29c80,0x35cb50d0223120,0x3560628e928900,0x40471968494e0,0x48072cc53a120,0x102b3b80d49900,0x25656882a71060],[20535,20527,20519,20503,1076,10,2,148,53,5,29,37,28687,41,21,17,1316,936,45,13,1568,49,1072,25,808,1700,1708,1692,1460,1696,1680,640,1152],[0xe6b16a4a0e62902018820600611,0x8611a57196a49c2018819002290,0xe6b16a4a0e62906208020802490]),
(0x17284e60227c02c5904c1e,[0x504680c971d60,0x2d246846813800,0x20ed2018b71820,0x488480cd3b960,0x10b385c969880,0x212b534c03b080,0x39a96280309ca0],[20535,20527,20519,20507,1304,10,2,408,53,45,13,520,25,5,152,29,1588,17,164,936,33,1440,1068,1168,428,41,1700,912],[]),
(0x11c284e60207c02c5860f1e,[0x50d200e971960,0x2d2d2046813800,0x488480cd3b960,0x25641880a0b4a0,0x88484ed33960,0x2da94046413800,0x10ce0054b29d00,0x1cce4054d61000,0x2d24680a870820],[20535,20527,20519,20499,1588,10,2,164,17,432,5,53,45,1296,25,1068,33,552,41,532,29,1568,664,37,1308,13,1712,1192],[0x57316a4a0c76906208020800170]),
(0x1382a623023160070e39df8,[0x2d2d3904803860,0x110768cc92b960,0x2da94102703860,0x25ae0088a1ac20,0x212b534c03b080,0xd07690c971560,0x10e848cad33960,0x35607086c22420],[20535,20527,20519,24627,1072,22,2,6,14,17,548,37,940,1180,45,29,28683,564,25,53,1316,1696,28699,33,9,1588,1300],[0xd7316a41c4930c810141e800829,0xb438ed498810158312812c02a09,0x8725aa62ce6290620801a802a18]),
(0x1a02a623023160070e39df8,[0x10676a12572cc0,0x20cd3918b2b860,0x14c76a14373080,0x212b534c03b080,0xc8b338ed49500],[16439,20527,24627,940,308,6,2,22,25,820,14,17,24615,45,548,37,1300,41,1068,33,29,564],[]),
(0x1862a623030160070e39df8,[0xce64910a2adc0,0x1d0372cc92b480,0x1905191aa61dc0,0x18ae191876a900,0x212b534c03b080,0x20e66b88c1aca0],[20535,20527,20523,948,1068,22,14,6,2,296,17,45,53,25,820,33,1072,24615,49,41,9,37,556,29,1568,932,1420,1692,1684,1440,1292,1460,1708,1300],[0xd7316a4a06731041014206000a9,0x57316a4a0663888103420600129,0xe6b16a4a0e3118a101020a00909,0xc6adc9520e62906208016201380,0xe5a5aa61d0628c4101020a020a1,0x8735875a9262906208017602980]),
(0x190281e6020f803871c1df8,[0x8266a12772c00,0x416a12732dc0,0x1163300254a1a0],[16439,20527,20519,1588,1072,816,18,14,692,29,53,9,6,2,292,41,45,25,49,37],[]),
(0x1b0281e6020f003871c1df8,[0x828481a672ce0,0x82849d666b800,0x25073088128c00,0x80849da65b820],[16423,20535,1588,1072,676,18,14,26,29,24607,37,45,9,6,21,2,24587,53],[]),
(0x260281e3020f6018cec61f8,[0x44868166724a0,0x18ad0098e52020,0x40d408654acc0,0x18ad4098153800,0x298d390a933860],[16439,20519,24627,1072,564,14,22,6,2,292,9,17,800,37,1588,928,1152,45,25,1300],[]),
(0x270290e18287300c666331e,[0x29ac48ca723840,0x10ad3058952000,0x4062152e5b500,0x298d38ca923840,0x148d4054e61800,0x405599ae22500,0x25cd38c2a02c40,0x15c40054663500],[20535,20519,24627,1072,1316,18,10,2,928,37,180,5,53,680,21,49,29,920,45,24623,33,1192,1296,41,1700,428,936,1564,664,1416],[0xd7316a4a0851882039820a00641]),
(0x246281e3020f6080cec61f8,[0x82868165724c0,0x44d4012572cc0,0x14cd4094163800,0x212b534c03b080],[20535,20519,20515,948,1316,22,2,6,14,288,37,544,9,17,53,1588,24623,808,1300,45,25,1700,33],[])]

set_option maxRecDepth 9999 in
private def da_14_5 : Ds := [
(0x2a0e90e18287308ce06331e,[0x20ae019ab61020,0x148e3218153400,0x20c06956c0b880,0x4ce580a722120,0x2d273046813800,0x11066142a039a0,0x298e10ca9234e0,0x2d2e0046811cc0,0x358e2146612900,0x28718e45a4a0,0x358a4146613880,0x11051342a01980,0x409419653b880,0x314e23468388a0,0x24ee02d4618820,0x298d38ca923840,0x1d2b50c2c03840,0x180e2156d48500,0x10ad0a186501c0,0x1d2e10c2c02d40,0x40b29928391c0,0xc15b8872a120,0x1889405ab51400,0x10a66342202140,0x2ce94006613020,0x20a6601ab71020,0x4066216549c80,0x11c54198053420,0x284aca2218e0,0x1488499a162800,0x1901291c95b400,0x1d2a70c2c02c40,0x298770ca923440],[24631,24627,24623,18,10,2,24599,1296,1068,21,156,896,45,804,1192,5,944,1688,1568,41,29,53,49,37,13,1672,436,1416,33,144,25,640],[0x4425aa62dc531c201881a200193,0x4615a67256a3a02018812c00253,0x46b10e4954b1882031c1a200471,0xe6b16a4a0e62906208020c0094c,0x93a18a6adc6290620801ca00983,0x57118b6a928398620801b800a43,0x61894b2a48e081076b01ee00a45,0x46b98b2a8c9188203a012c01131,0x8629c769969080622901f20188c,0xa6b98b324e82902018818201903,0xe5a5a7619480806229020c0214c,0x66a98b720e92902018818202270,0x8638ed4ad46080622901ca02470,0x87358b524e6290620801f20260c,0x3514c713569731040801ee03114,0x5635c92216a080623981b803130]),
(0x501e70103f80383871c1df8,[0x20e6105606b920,0x8203a189538c0,0x1cc8089606a920,0x20e6489a15b800,0x8204a187538c0,0x1cc8081a972c40,0x1cc8481a258c20,0x4024998850ce0,0x1cc8081a958c40],[24631,24627,24623,2,6,304,30,26,18,14,1068,33,9,1280,1204,53,49,1432,41,45,1572,1200,1448,1676,1548],[0xc5b92d51cc82906208006e00447,0xc72da9508202906732006e009c1,0xa7352c5a0e62906208007401207,0xe6b16a488203150720c20e0120b,0xa4b96d620e61040520c1b401407,0xe6354b49c833150208020e022c8,0xa6b9895882029068398074023c0,0xa725ab61483104083981b4029c0]),
(0x460281e3020f6018cec61f8,[0x82d419205b8a0,0x8012996e4b500,0x40868966724a0,0x4d315614a1c0,0x1163300254a1a0],[16439,20527,20519,24619,1068,564,14,22,37,6,2,41,9,24587,17,25,45,808,29,164,49,1556],[]),
(0x446281e3020f6080cec61f8,[0x82868165724c0,0x44d4012572cc0,0x8012996e4b500,0x1163300254a1a0],[20535,20527,20519,20515,1332,22,2,6,14,808,544,9,37,292,45,1556,1152,17,53,29,1704,1300,1316,33],[]),
(0x458281e6020fc01870c1df8,[0x25ab5104503860,0x40b309ae49d00,0x408488ee33560,0x808684ce3a560,0x212b534c03b080,0x1dc61054063500],[20535,20527,20519,24619,1068,14,2,6,24587,9,41,21,37,672,948,1704,292,29,1564,45,53,17,788,1316,1304,28691,684,49,664,1152],[0xb721a761862215410241ee02a09,0x4731aa5a4e3418a208020e02a18]),
(0x2c1dc1e60070c0c071c1df8,[0x2568088aa23800,0x940424eb33820,0x141408eb71920,0x82a58107724c0,0x82a580c93b900,0x212b534c03b080],[20527,20519,34,24619,1580,26,2,6,18,14,944,9,300,37,1704,21,41,28695,45,29,1312],[0x96b14b39862081052381b800b09]),
(0x2b2862c040e6078a038dd8,[0x4096216773440,0x50d1018b71d20,0x502680eb73120,0x485858d3b920,0x52d3816c70900,0x102b6144668120,0x2c489a772d00,0x102684eb63920],[20535,20531,20527,20519,816,2,24583,53,37,932,9,412,49,5,1308,300,29,648,1312,45,21,548,33,1332],[]),
(0xa82982c040e1878b039df8,[0x4496216773400,0x8276812872d80,0x2c489a772d00,0x448701a74ad80,0x1163300254a1a0],[16439,20531,20527,24619,300,6,2,9,14,28691,45,1076,28695,1332,33,24615,804,1308,560],[]),
(0xa62862c040e6078c039df8,[0x44d3816872580,0x4476812c72d00,0x90d4858b71c00,0x1163300254a1a0,0x448701a74ad80],[20535,20531,20527,944,1308,22,14,6,2,300,9,540,45,53,28699,1556,33,1332,1076,29,1312],[]),
(0x1282982c040e1878b039df8,[0x901680eb73120,0x4496216773400,0x8085858d3b920,0x212b534c03b080],[16439,20531,20527,20519,560,14,37,6,2,24587,9,28715,1064,936,49,820,1312,21,300],[]),
(0x1862862c000e6078f039df8,[0x4480352772d80,0x82041d6d72580,0x20ec10540725a0,0x4096a0675b040,0x50d4818b71c40],[20535,20531,20527,1328,300,6,2,30,22,14,9,808,45,1408,24611,53,1684,32787,37,816],[]),
(0x2302832184878073666331e,[0x4c02912d5b980,0x1584305496b800,0x25073088128c00,0x158d7048951800,0x406695245b980],[16439,20531,20519,1072,944,180,2,37,18,10,21,13,24599,49,41,436,24603,5,45,29],[]),
(0x22c298206427801f1efbc00,[0x12110d6c711a0,0x9830814973480,0x86c485406b880,0x4046896372580,0x40d225c262c60,0x2c491026ac60,0xc2e1308a481a0],[20535,20531,20519,1072,10,24591,2,24583,1288,1408,172,53,17,804,13,560,49,37,680],[]),
(0x24c283260606300c79e0cde,[0x1d8d401c9504c0,0x5003b16d4b8c0,0x4096196d720e0,0x4093b50e5b0c0,0x18ec485c0521a0,0x212b534c03b080],[20535,20531,20519,688,18,26,10,2,180,37,29,1040,33,21,436,53,936,49,1160,5,24623,24619,1672,172,1552],[]),
(0x5e0201f300301878f039df8,[0x40241da972d40,0x21470898b72400,0x20ea589814b800,0x820521a75b920,0x212b534c03b080],[20523,38,24631,24627,308,6,2,30,22,14,9,560,1664,1420,1564,808,41,45,24611,33],[0x7535852212b70c410181f2006a1]),
(0x44c283260606300c79e0cde,[0x4ed400cb73120,0x25ab3844819800,0x5075818d33920,0x25ab380481b820,0x256d4006613820,0x40961d686b8c0],[20535,20527,20519,20515,1332,26,2,18,10,172,29,33,37,1040,672,49,5,936,1160,45,28687,1408,13,1460],[]),
(0x5420f380066cc8c671801e,[0xd666888a714e0,0x4a86808c72d20,0x12d2058b720a0,0x102b6144668120,0x96d30caa710e0],[16439,20527,20503,20499,1588,816,10,2,180,53,5,13,49,400,41,21,33,24619,1192,45,436],[]),
(0x55203f80078c3837940cc0,[0x56d3006a708e0,0x5666804a70ce0,0xc4e290090ad00,0x86e2142802d20,0x56071c6a134c0,0x212b534c03b080,0x20893386a28980,0x40d3396718940,0x24a86b84a20d80],[20535,20527,20507,1204,1316,2,24583,684,45,21,53,9,436,1560,25,17,776,5,256,13,556,33,1036,1312,944,29,1160,37,1192],[0xe6b16a4a0e629062080210008b0]),
(0x5520cf8001ef0a01e5b200,[0x5626808971460,0x46b409a472400,0x4495810d71060,0x3560628e928900,0x250e1858d50800,0x40d40d6e28920,0x2d22c6e488a0],[20535,20527,20515,1312,428,2,20487,5,33,552,45,25,272,9,776,17,1316,948,49,13,1564,53,37,1332,1296,1300,1420],[0x66b1c82092b3a8a308018e0180c]),
(0x15420f380046cc8c671801e,[0x4ad4016c71120,0x52d2018b720a0,0xa86848c72d20,0x212b534c03b080,0x2dae10c26014e0],[16403,20535,1588,1424,400,10,2,176,17,13,5,648,816,45,1204,21,1316,49,33,29,1044,28703,812],[]),
(0x1702c3260406303079e0cde,[0x4075a58e33500,0x2568004471b4c0,0x2d2d1882502080,0xc4b2150e4a9a0,0x5276810c32dc0,0x356928c0e09040,0xc4b539246a0a0,0x409399ae5b100,0x212b3844e19800],[20535,20527,20519,20515,1588,26,2,18,10,420,33,13,5,176,45,416,1068,37,28703,1664,53,41,49,180],[]),
(0x1702c0e6001ecc0c6183fc0,[0xc475858e33400,0x40b10d0e49da0,0x40b399226a060,0x256e2140a0b500,0xc227196c680e0,0x2c0d4246510480],[20535,20527,20515,1588,160,2,26,18,10,5,1152,33,944,53,37,428,1416,13,692,45,21,180,29,1192,164],[]),
(0x7c0003c19866f0f01e7b300,[0x250b08d4e60040,0x2d4c1a4ce38900,0xd2e0096d52020,0x9230056d521c0,0xc490054e5b500,0x24687280c08960,0x212b009ca60460,0xd227056d52000,0x861521c06ad20,0x246e4282c00960,0x250352c0e0b040,0x25041898152c00,0x246852c2c009c0,0x9041854d32400,0x29661a1803a440,0x212a0896460c00,0x9032014d49820,0xd060896d52400],[24631,24627,436,10,42,2,34,26,18,688,13,1416,45,5,144,21,1568,1672,49,936,53,1152,29,37,1688,1552,640,1432],[0xb718a43a4206350a1881ca00117,0xe6b0625a928080e629021200145,0xb7292829020634623981cc00313,0xe634a4398204a16a18821200514,0xb538e61898d080a44a01cc00c4c,0x65b4624a98e080e82901ca00d44,0xa5b0a439820189286b818001301,0xd6396a188e6290204a01bc01303,0xe6b128398a45a86208021401310,0xe6b0e6290625a8204a021601311,0xe6b16a4a0e62906208021801330,0xe6b16a398a44a06208021a01710,0x5239281896a398206b017201f00,0x5711ac080e65a8624a01720200f,0xe634201896a290e64a02140204c,0xe6342018928290e65a821a0204d,0xe63420188a4399285a8218020cc,0xa62dae4a062080e62901800240c,0xe635280816a188a43982160244c,0xd73128080a4398625a81bc02c0c]),
(0x25420ce061e0fcac061801e,[0x1ca668d6c23840,0x148e3982302c40,0x1cc560d6d23840,0x188e3896c41460,0x35c560c2702840,0x148e38d6d01840,0x25482858b33400,0x39aa0804819520,0xcee608aa219a0,0x148770d6d01840,0x3965484cd3a000],[20535,20503,20499,1040,948,10,2,24591,53,17,13,5,24583,33,25,49,21,45,424,512,1568,1288,1436,148,180,800,29,400,24623,1196,520,1444,144,1664],[0x62914b3a12c734201881f400a60,0xe6b16a4a0e62906208021c00aa0,0xa7358b2912839862080186028a0]),
(0x24320ce6001ecfc36183300,[0x1ccd1858e50800,0x2e10c862ace0,0x1ccc08dae50040,0x148b5240e0b500,0x212b534c03b080,0x382d590c9380a0,0x39a161ca3228c0,0x40d19c8e288c0],[20535,20487,2,24627,640,18,26,10,21,432,5,1032,49,41,29,24607,1664,53,1304,416,45,33,37,24623,936,13,1196,1572,136],[0xd7316a31d28080a418821000245,0x9439ac5a8e62906208021e0090c,0x87258d5a820188a439821602033]),
(0x254230e060663f2f7960000,[0x142468d6c70040,0x86d2154073020,0x2d215c33ac40,0x86d20540638a0,0x4046956331c40,0x1483081cd62c40,0xc4468580538a0],[20535,20499,1204,948,1552,10,2,156,5,424,1428,24619,13,1288,49,24599,29,53,1664,1700,1196],[]),
(0x44320ce6001ecfc36183300,[0x2d72ce430ca0,0x15ab5102803920,0x40b389ae21860,0x2e10c862ace0,0x11a65854249400,0x2d19d6e288c0],[20535,20527,20487,2,24619,26,936,18,10,45,53,640,41,5,21,1416,28723,13,33,144,24591,1688,1304,1032,37,28711,29],[]),
(0x454203f80066cc8c671b300,[0x56d20069138a0,0xdab50826038e0,0x15246858b43800,0x1163300254a1a0,0xd6d3082a038e0,0x2e2a4481b480,0xc4d31c0e0ad40,0x96d31c0a09060],[20535,20527,20487,2,24619,10,24591,5,684,45,384,1424,53,1192,136,13,812,21,1048,37,1700,536,1332,1684,29,17,1312,1564],[0x8731a92916a3986208018802823]),
(0x30cf03d80600f0f01e7b300,[0x46072d0548940,0x540188a922d00,0x148e52d8139800,0x2caa704e331000,0x56070ca922840,0x2c0a21447184c0,0x2d4e21467100c0,0xc227214d58120,0x28a402ce233820],[20527,42,20487,2,24599,18,34,26,10,45,24591,13,29,1416,28711,5,424,144,21,640],[])]

set_option maxRecDepth 9999 in
private def da_14_6 : Ds := [
(0x580270103b8e383871c1df8,[0x20c7105ae58120,0x44041987725a0,0x18e80896073520,0x1ccd489611a000,0x9203a18d0b8c0],[16439,24627,24623,304,6,2,30,26,18,14,692,1192,33,1324,9,24611],[]),
(0x53020e203e003f3f7ff8000,[0x1464105ae58140,0x148d5096170c00,0x148d0046e5a840,0x144d7102b02860,0x212b534c03b080],[20535,20523,1204,34,680,18,14,26,6,2,24587,21,32799,9,1536,45,24623,53,304,41],[]),
(0x7c0003c781e0f0f01e7bfc0,[0xc024ac2e6a140,0x4435a5a870140,0x256a0898372000,0x212052c830b040],[24631,24627,436,10,6,2,42,38,34,24623,1568,53,45,36895,26,22,18,1672],[]),
(0x4c0e02864c01303d898f1e,[0x29ac3846413800,0x3560628e928900,0x866721a9628a0,0x398a30c82015a0],[16439,16435,20527,20523,1196,560,49,656,53,948,41,13,432,10,45,29,17,5,24611,2,28679,37,25],[]),
(0x5062180c3b0ff8000039df8,[0x18a341d6e53480,0x1163300254a1a0,0x10653a14e5b0c0],[16419,30,20535,20531,1460,1196,33,796,22,49,25,6,2,28683,41,17,14,24595,53,9],[]),
(0x154c0e985800c0c1e53e80,[0x212b534c03b080,0x20a9711a03a8c0,0x1887024ab621c0,0x1cad3310b491c0,0x2124694ca01dc0,0x25070b88b281a0,0x14ed2312a419c0,0x22439641a540,0x10c51392a38180,0x14ec434ca225c0],[20535,20531,20527,20523,1196,164,41,33,1,560,25,49,17,272,45,37,776,53,9,24,5,21,1028,29,13,548,800,1048,1168,1436,1300,1408,1456,1700,1696,1560,1552],[0xe6b16a4a0e629062080220000a6,0xe6b16a4a0e62906208022200168,0x36356a310e92a1c1100222001c8,0xe6356a310e92a06110022200238,0x36b16a4a0e6291c208022200298,0x17340c52ce64a0a418818e00530,0x1735805a928398a418818e00ac0]),
(0x540c0e865803020671b31e,[0x212b534c03b080,0x1ccc48dcd5a040,0xc47721866a920,0x25c831c2202c60,0x35ca580451a420,0x29c8290401b020],[16439,20531,20527,20523,1196,560,10,436,45,37,13,2,5,49,24583,53,41,29,1024,25,17,1588,180,1436],[]),
(0x550c3281d8030207940cde,[0x40c419ae524e0,0x40d41d8e51920,0x3587700a95a820,0x1ccc4848d5a000,0x4096350e328e0,0x29c82902203060,0x31c6684875a800,0x390a10c2502480,0x27439896a8c0,0x38c9208e302d00,0x104a5b90c198a0,0x398d214233a960],[20535,20531,20527,20523,1196,2,168,45,37,25,53,5,928,20515,49,33,17,688,41,13,9,21,296,29,544,416,1436,436,1444,1456,1052,1560],[0xe6b16a4a0e629062080224001a1,0xa6b1c54a0265906201c22400261,0x37344c52d28398a408019200503]),
(0x550c0e985800c081e5bec0,[0x40d1292e5a060,0x3563700ea62420,0x28437048d62000,0x2dc9180cd38820,0x35c9180ab3a820,0x21c931007088a0,0x9c8184c022d40,0x25c839424034c0,0x39aa394241a580,0x18e45b9022a580,0x212b534c03b080,0x9c81a8c123000,0x5cd101235a140,0x35c91aca03b020],[20535,20531,20527,20523,1196,2,164,49,41,33,1024,5,37,21,25,548,9,28687,17,45,29,53,928,692,272,1576,1436,1544,13,800,1692,1580,1052,1432,1684,1296],[0xd7316a4a0e62144308022200069,0xd7316a4a0c70808518822400189,0xd530ae424070988b18822400219,0x3709ac5a928398a408022600303]),
(0x5c0c0e86460c0807860cde,[0x40b5192e6a0e0,0x1d666808a62420,0x148c488ce5a060,0x25c818824034a0,0x2dc6684a762400,0x21c92902301840,0xc4c411ae524a0,0x29cd30440620e0,0x1cb505276a0c0,0xc4c4914e6a0a0,0x35ca584471a400],[20535,20531,20527,20523,1196,18,2,10,164,5,41,49,25,784,33,684,21,53,13,436,45,29,1288,1672,28703,160,1564],[0xc1b56a3102e3a4a810022200095,0x7719ac5a9282906208022800303]),
(0x50c23018661803031e7bfc0,[0x14864254e5b0e0,0x10a6721495b0e0,0x14895998e428e0,0x1163300254a1a0,0x14867290b4b0e0,0x1cae3214d59120],[20535,20531,1460,1200,34,26,2,18,10,172,37,49,29,928,53,45,21,24599,13,1688,1696,28687,1568,41],[0xb68883730c829c204a820000151,0xe6b16a18928398a408022600454,0xe6b16a398a418928080228004c4,0xc7216a398622912d08022800834,0x46b16a1890931cae08022600854,0x94398d5a8a43986208019401430,0x9721ac5a8e629062080194028c0]),
(0xb0a628c4c00787c038dd8,[0x1ac3ad0252420,0x3160708ca69420,0x39ac3850232960,0x39ab504c04b0e0,0x1d4e0048b1b440,0x29c76046d20800,0x2d8e080c72b440,0x316e080ca2b440],[16439,20531,20527,20523,1196,932,2,41,28679,17,49,29,53,276,688,45,37,1076,33,25,5,820,21],[0xb6b90c11d43224c50801e802490,0xb6b98848d47308850801e602a80,0xb6b1ca1a507308850801e603500,0xb6b14e11d0930c850801e803840]),
(0xf0a32864c01393c098c1e,[0x11476046b13800,0x1d446846b13800,0x10ea5846c13800,0xe46846c12960,0x358e004c742d40,0x396d2052031d80,0x396d2b028010c0],[20535,20531,20527,20523,1196,10,2,424,45,13,53,904,49,520,29,17,25,41,5,28679,21,33,1076,816,1444,1560,1428,688,1696,1552,1568,1692,1688,408,1288],[0x451cae4a18d32c201881fe03840]),
(0x4b0a628c4c00783c038dd8,[0x2dac380c272420,0x2da76012271820,0x2dae004c24b0e0,0x28ee0048c1b440,0x1a762c8251820,0x304e0050d2a960,0x356e004ca4b0e0,0x3982314030ad00,0xc883b8c22a540,0x39ab2240509cc0,0x28e26806c71020,0x21c520d89128c0,0x98e080a742d40,0x1dcd1048b4a800,0x38ed190060a920,0x18a96388d1a160],[20535,20531,20527,20523,1196,2,932,41,17,1072,29,49,33,28679,37,53,9,13,45,21,288,5,25,820,688,552,1312,1560,1556,276,1292,1700,1432,1680,268,1204,912],[]),
(0xd00a3286460038361e0cde,[0x1ac3a88658820,0x2dac380a623820],[16439,20531,20527,20523,1196,804,692,18,41,53,49,10,21,424,45,13,29,5,2,28679,25,904,800,1552,1424,1288],[]),
(0x2a00a628c4c00787c039df8,[0xc896a0e6728a0,0x102b6144668120,0x21a620dc9628a0,0x14c96a16473060],[16439,20531,20523,24623,564,14,22,41,812,49,17,6,2,25,308,28711,33,9,45,29,820,908,37,1664],[0xd5b98848d47308810141e602029]),
(0x460703801604f071f83dc0,[0x1626858a1b8c0,0x212b534c03b080,0x46202d4d71980],[16439,16435,16431,20523,940,432,45,692,53,1064,49,800,25,29,1200,2,24583,21,5,41,28691,13],[]),
(0x70008c08799ecff00003fc0,[0xcc1100e86b980,0x34e6188a123800,0x212b534c03b080],[16439,16415,26,20531,1204,1060,29,1432,53,692,18,33,49,21,32811,13,10,24591,6,24579],[]),
(0xa807038013047270ec61f8,[0x456ad81538c0,0x212b534c03b080],[16439,16435,16431,20523,940,796,45,560,14,49,53,668,41,25,1172,17,21,9,28707,24587,6,24579],[]),
(0x60c0703801604f0f1f83fc0,[0x4433018d72d40,0xc46601a172960,0x212b534c03b080,0xc4b6998172800],[20535,20531,948,1328,1436,18,10,6,2,24591,1200,41,796,25,1048,45,32791,13],[]),
(0x1cc2cc207980c0c01e7bfc0,[0x462501a873120,0x2928188a123800,0x212b534c03b080,0xc014a18a73440],[20523,20519,34,24631,1460,26,18,10,6,2,24591,680,13,1296,37,32799,49,1560],[]),
(0x3383381806001f1f3effc00,[0x883081aa73160,0xc440816c729a0,0x212b534c03b080],[20527,42,24631,50,1200,34,45,2,6,10,14,24595,32799,32795,53,17],[]),
(0x1f81c7f8f80000003effc00,[0x82a00c8873520,0x864525a870020,0x212b534c03b080],[16427,38,34,24595,14,10,6,2,28727,1588,46,17],[]),
(0x1624c2604610fc01e3bdc0,[0x4436814873160,0x4486296373400,0x286096a6b860,0x3560628e928900],[16439,20531,20527,20523,1196,1064,6,2,24587,9,28703,45,692,20495,49,17,780,33],[]),
(0x5624c2604610f801e3bdc0,[0x4486296373400,0x44c40daa72c00,0x86a585cd62000,0x6a1050d32d80],[20535,20531,20527,816,1304,6,2,24587,41,1196,800,672,53,1064,432,45,9,524,1460,13,25,1332],[]),
(0x1502702185010f301e7bfc0,[0xc4b60101729a0,0x86a5858873400,0x212b534c03b080,0x35cc3a44402ca0],[16439,20531,20527,812,436,10,6,2,20523,1196,928,948,25,552,13,692,24611,37,1200],[]),
(0x14c24c2604010fc01e7bfc0,[0x86b501a173100,0xc286894073160,0x212b534c03b080],[16427,20535,1460,1196,424,10,6,2,37,20531,684,18,13,948,24611,21,26],[]),
(0x15424c2604410f801e7bfc0,[0x86b505a873000,0xc4a5818873420,0x8686056a73400,0x212b534c03b080],[20535,20531,20527,816,1048,10,6,2,24591,692,1196,948,556,53,936,20523,49,45,37,17,1200],[]),
(0x2a02462304310760f039df8,[0x298d088c82b800,0x28608ea5b9a0,0x29ac104a732000,0x94809dab73000],[16439,20531,20523,20515,1200,308,6,2,22,33,14,41,25,17,544,9,49,28699,1036,1300],[]),
(0x29827020c58107184e3e1f8,[0x44c400aa72da0,0x82d2810a72d80,0x29ac1046522000,0x80a5a18e684a0,0x31aa080851b840,0x500128ac5b9a0],[20535,20531,20523,20515,1200,14,2,6,24587,9,948,676,45,41,788,21,17,1696,33,28691,1292,53],[]),
(0x50c0f038798030301e7bfc0,[0xc4908148731a0,0x6a6882963900,0x250d188c13a800,0x86a6818870520,0x25a8105ca38c00,0x25ae004c33a040],[20535,20523,1460,1192,34,26,18,10,6,2,24591,13,680,49,28703],[]),
(0x68004c2604610fc01e7bfc0,[0xc4b6a18172800,0x212b534c03b080,0x14110dcb6a180],[16439,20531,692,18,1040,944,26,33,10,6,2,21,24591,13,29,1304,20527,684,41,1664,32807,1332],[])]

set_option maxRecDepth 9999 in
private def da_14_7 : Ds := [
(0x1c033008781ecf306183fc0,[0xc48684e071980,0x40330987721a0,0x212b534c03b080,0x44660ced72000],[16439,20531,20515,1460,940,26,18,29,692,49,10,6,24591,13,28715,32807,37,24579],[]),
(0x18636000f80f8760c0ffc00,[0x4023918e68d00,0x86101d8d71100,0x80820da1730e0,0x104104ec53460,0x8813a06d63800,0x20871054d1b800],[20535,20531,20515,30,1436,22,14,560,33,6,2,24587,41,17,1292,49,37,32795,53,9],[]),
(0x1e03601300c01f1f3effc00,[0xc825858a73400,0xc202096d53980,0x11ab1046a73000,0x212b534c03b080],[20535,20531,20527,1200,1316,30,22,14,10,6,2,24595,1068,17,32795],[]),
(0x7000f01879e030301e7bfc0,[0x250d188e133800,0x86a6a58070500,0x25073088128c00,0xc024258d72820],[16439,20519,34,24627,928,26,18,37,688,10,6,2,29,432,692],[]),
(0x7c0007c0f9c0e0e03effc00,[0xc291100e43540,0x8011910e525a0,0x212b534c03b080],[20523,38,34,24631,1568,46,26,22,41,948,14,10,6,2,49,544,17,53],[]),
(0x8c0e03062c04013d898f1e,[0x40a5b0ee491a0,0x3560628e928900,0xe46852c72960],[16439,16435,20527,20523,1068,560,49,656,53,180,41,2,13,45,10,5,24591,33,29,1160,24607,25,37],[]),
(0x6181060cc30ff8000039df8,[0x40241d2e5b580,0x212b534c03b080,0x80c69d684b820],[16419,30,20535,20531,1332,284,6,2,33,25,22,9,816,14,28691,53,49,45,1428,28711,17],[]),
(0x1280e030c2806007b039df8,[0x3560628e928900,0x82071d8a6ad20,0x39a930c2403100,0x398b080a2329a0],[16439,16435,20527,20523,1076,304,6,2,53,33,17,552,14,45,9,1164,37,25,24607,49,21,668,41],[0xe6b16a4a0e62906208022a03840]),
(0x1e027820c00e78183039df8,[0x1d0b104c92b800,0x8295818773500,0x82b481a8730e0,0x2d07488c12b800,0x212b534c03b080],[20535,20527,20515,30,1308,22,14,6,2,308,33,796,41,1576,53,9,1200,49,32787,45],[0xd62d483a5c4198a208022a00a88]),
(0x8b0a63302310087c038dd8,[0x44a5812d71d80,0x44b500ed72580,0x5476012b709a0,0x4476012d53960,0x284c384ad72400,0x8eb5006c42420,0x40a5b44e49d80,0x10665b92d29d00,0x4026b12e3a960,0x54d101cb624e0],[20535,20531,20527,20523,556,2,24583,29,41,21,912,37,13,816,1152,648,9,300,5,164,28707,49,53,17],[]),
(0x6181062c040fe0183039df8,[0x2187104cd2b800,0x20ec688c12b800,0x1163300254a1a0,0x82c681c85a4e0,0x8084858e3ada0,0x989381cd5a020],[20535,20531,564,14,1072,30,22,6,2,288,33,9,25,45,24603,49,17,1420,796],[]),
(0x1600a63300310007c039df8,[0x1163300254a1a0,0x80762d2e53420,0x25ca004a733440,0x39a9588a133000],[16439,16423,20531,1456,1068,308,6,2,37,17,14,9,24595,25,22,41,24603,29,53,33],[]),
(0xe627820c70e60000039df8,[0x20ee5886122400,0x1163300254a1a0],[16419,30,20527,20519,24631,540,14,33,820,22,37,17,49,6,2,25,24587,9,53,45,284,1548,41,1684],[]),
(0x618081cc3bcf980000c61f8,[0x4c74810d71440,0x212b534c03b080],[16419,30,20535,20507,22,1556,1204,33,540,14,25,53,17,28719,37,32811,2,24583,49,5],[]),
(0x950c330187820337f58000,[0x4a400d8973440,0x40548d8e69040,0x4646804c4b8a0,0x25489846b860,0x1163300254a1a0,0x646852c138a0,0x25c20810432860,0xcad12c08091c0,0x236352e228a0,0x31c4680c55a820],[20535,20531,20527,20519,548,2,164,45,5,53,49,420,9,784,25,17,280,37,1036,13,21,688,136,1416,256,560],[0xe6b16a4a0e62906208022c00298]),
(0x950c336001e03c36103ec0,[0x4e36004b719a0,0x4ed1018b71860,0x6b3844c719a0,0xe2684cb73060,0x23399696b040,0x46d31d6c70800,0x396c4100a088a0],[20535,20531,20527,20511,556,2,24583,25,37,784,13,45,33,1076,9,284,5,416,1164,1032,49,29,1308,53,520,1564,1560,1420],[]),
(0x630003d8679803036183fc0,[0xc4d3a02e01920,0x18674a02c009c0,0xc474242c034c0,0x1cc148c0e5a040,0x8660052b434e0],[20535,20519,34,20511,26,18,692,29,10,2,37,5,152,21,53,1560,928,944,13,24591,49,45],[0xb539ac4a0e62906208022e018c0]),
(0x1430c0f600060cc06183fc0,[0xc413990e5a800,0x40670da24ace0,0xc4071d065a820,0x212b534c03b080,0xc40438eb32820,0xc475382c020c0,0xc4072ce133100,0x18e0724411a9a0,0x1cc06b8411b120,0x31ca188a622ce0],[20535,20531,20527,20523,180,2,26,18,5,10,936,53,45,29,13,680,37,41,1176,33,432,1024,49,1664],[0xb73581009281a8e531022000055]),
(0x1c0ef00079980c0c6183fc0,[0x250b0994e280e0,0x1cc8189614b400,0xee10d0c49820,0x29c82902b03120,0x2dc9290ca3b500,0x212e2282b380a0,0x27424461a9c0],[20519,34,20511,26,20487,2,18,10,37,28695,29,5,21,28687,1176,940,45,53,1152,41,49,13,1536,24631],[]),
(0x230b83c004e0758203e1d8,[0x448580ed71580,0x3560628e928900,0x4085b44e3b0a0,0x48584ed2b980],[16439,20531,20527,20515,812,920,2,412,49,180,53,33,41,21,1308,37,1204,24587,45,5,13,1332],[]),
(0x830b83c004e0358303e1d8,[0x44b3958d72000,0x448580ed71580,0x21ac2854221c00,0xa8584ec6b840],[16439,20531,20527,20515,812,304,2,1332,33,684,21,24583,49,5,41,564,45,904,25,37],[]),
(0xa30b83c004e0358203e1d8,[0x448580ed71580,0x4a8580ec139a0,0x15026852b3b800,0x105604eb139a0,0x40d120ae59d80,0x44b415cd61c00,0x44b400ad71d80,0x212b534c03b080,0x40b4144e61da0],[20535,20531,20527,20515,812,2,24583,21,37,664,33,49,9,156,1172,29,896,5,28691,13,268,412,1568,1332,1168],[]),
(0x780021c33a307867f0001f8,[0x19a50888a1b800,0x80a284ee4b4c0,0x5403092d3b8a0,0x1423152d3b020,0x18ad508811b800,0x2a689253b8c0],[20535,20523,1076,808,22,14,6,2,24587,25,1184,41,1572,49,17,53,9,28691,29,948],[]),
(0xca0b83c004e0750303c1f8,[0x80b415ae61c20,0x407634ae42c40,0x80d2858e5a0e0,0x80c3a16e69420,0x408588ee2b580,0x8056850e3b160,0x3560628e928900,0x38a83244a01c60,0x396d1904a030c0],[20535,20531,20527,20515,820,6,2,24587,25,13,45,21,432,920,9,29,37,1308,684,33,41,17,49,788,1184,53],[0xb18888539a7624c508022c00213]),
(0x1340b83c0046134c181b31e,[0x48c2810d71d60,0x4a8580ec711a0,0x148b404cd71c00,0x150d2052b11c00,0x2dac2846413800,0x2d8d2046513800,0x504680ab3b980,0x504680eb2b980,0x31ab4046413800],[20535,20531,20527,20515,812,10,2,33,664,21,1328,49,180,41,17,29,28687,5,37,25,45,1204,1696],[]),
(0x6030b83c004e0758303e1d8,[0x4454016d730e0,0x1da808122538a0,0x15a70a0c24b800,0x14ed1052b32000,0x4026a1855b8e0,0x254641c65239a0,0x24ca2b4881b8e0,0x505608eb6b800,0x1da8081424b8a0],[20535,20515,20511,20503,2,24583,5,24627,29,1328,25,21,1428,1664,812,53,564,904,37,1072,676,1680,1164,392],[0xc5b5c441847195490801ee023a0]),
(0x17839804380f180730c61f8,[0x82702585734c0,0x1925105475b800,0x402519a7624a0,0x14c91056753800,0x192511d415b800],[20519,20511,20507,22,24631,14,6,2,24587,25,1460,33,1072,1192,1564,9,1316,53,41,49,29],[0xb6b90c4a8e4198a208020e006e0]),
(0x3801660cc00e7860c039df8,[0x82968168730e0,0x21a7104891b800,0x28cd49d000b080],[16439,20515,30,24627,1308,308,6,2,22,33,25,820,9,14,24615,49,1324,28691],[]),
(0x3800e1cc38ce1860c0c61f8,[0x40d4a0c22b8e0,0x20ed484821b800,0x40d2890e3a4c0,0x1163300254a1a0,0x82d499003b8a0],[16439,20519,1588,1060,30,816,22,33,14,25,540,2,5,24583,17,28719,45],[]),
(0xe3ce3df87e00000007bfc0,[0xc4048568538e0,0x2507188c123800,0x212b534c03b080],[20519,34,30,24591,10,6,2,50,42,28719,1704,37,22,25,18,796,13,45,1456],[0xd5a92810407330a41b81dc00391]),
(0x2a01e028001e0f70e07bfc0,[0x86b4018773420,0x868581a773020,0x80871d816ac60,0x102b6144668120],[16439,16431,1332,428,10,6,2,22,18,28699,13,25,20531,936,28711,812],[]),
(0x386219cc03c1e0070ec61f8,[0x5603094d4b8a0,0x19a50890b3b800,0x44b681454b8c0,0x413152752da0,0x18ad589013b800,0x4b69927504a0,0x18ad5810238c20,0x5622814d48cc0],[20527,24631,1588,812,22,38,2,6,30,14,1328,9,1044,25,292,41,1420,53,45,33],[]),
(0x3e03e000781e7070e07bfc0,[0xc40485a8638e0,0x25071896153800,0x614a1aa608e0,0x20e90816351040,0x823381a961100],[24631,50,24615,34,30,42,22,18,10,6,2,1436,432,13,37,53,816,45,1680],[0xb525ae29062081073301b400781,0x6291cd62d4941c620801d800f80])]

set_option maxRecDepth 9999 in
private def da_14_8 : Ds := [
(0xa62e003c43e601f0e39c00,[0x44c481a472c60,0x106c488c12b800,0x28cd49d000b080,0x4496016473460,0xc8c008a933820],[20535,20531,20499,14,908,22,6,2,308,1328,17,820,24615,25,940,49,1060,53,41,9,45,37,33,780],[]),
(0x586078333b0180070ec61f8,[0x5203094d638a0,0x292c3086121400,0x8ca080ac73520,0x1412898d724c0,0x18ad488e042820],[20523,38,20507,22,24631,30,14,548,41,6,2,308,17,25,804,1044,53,9,1580,49],[]),
(0x541c0087866cc80671b300,[0x86c004ce3a1a0,0x2e2a46813480,0x3560628e928900],[16439,16435,20515,1460,416,10,136,2,45,13,5,53,812,49,1204,1316,21,688,33,28703],[]),
(0x941c009e0668cc0671801e,[0x15846806813820,0x1163300254a1a0,0x150d2046c13800,0xd87718aa69040],[16439,16435,20515,1456,416,10,648,13,2,5,24583,49,45,25,24619,17,560,53,29,24615,804,33],[]),
(0x130cc3df866000001863fc0,[0x4024254e59c60,0x212b534c03b080,0x202e124ed30060],[16423,34,20511,26,20487,2,24631,37,1304,29,10,13,24591,53,28723,5,1456,1160,18,28695,21],[]),
(0x4151c0087878c3c07940cc0,[0xd027012c2b420,0x403331ae41c40,0xca86092169000,0x21a3705222a800,0x20622a42e03480,0xc48704ad23000,0x9837008829820,0x29a7705265a000,0x5ca180cd38900,0x35c83a9201ac20,0x39833848d29800,0x2a1a0cd708e0,0x39a33852c2a800],[20535,20531,20515,1456,160,2,5,384,33,9,49,45,256,21,53,776,692,37,17,25,13,292,536,1064,1548,544,1536,1160,1664],[0x2735835a8a44a0e608018e03028]),
(0x15183087a60c3c07940cc0,[0x1466844c70ce0,0x1a85058271c60,0x3560628e928900,0x21cc1848d28800,0x31c83848d29800],[16439,20531,20523,1072,1448,160,2,5,33,384,49,45,21,256,37,41,776,53,1204,13,692,17,28703],[]),
(0x14d80c87a60ccc06703300,[0x40830d2e2a840,0xc483b00e099a0,0xc460818e3a140,0xd4669c2c03840,0xc47005866a140,0xcca61c0d0b840,0x39014946413400],[20535,20531,20523,1072,1448,10,416,2,49,5,13,136,33,17,692,768,53,45,640,21,1204,1700,148,28703,29,1552],[]),
(0x14d8c09e206ccc0670001e,[0xdac50906714e0,0xd44688c871ca0,0xdaa608a6720e0,0x1daa60d265a040,0x11c800449198a0,0x19c438c2a03040],[20535,20531,20523,1072,1448,10,416,2,13,41,33,648,17,5,640,768,152,53,21,24615,28703,37,45,29,1296],[]),
(0x15580ce1a18f0301843e80,[0x503301ae49c40,0x20271b40c325c0,0x18e02910e0b140,0x18e07208253020,0x2067105a662400,0x5074b40a30dc0,0x40a1a4ed321c0,0x1880638e851440,0x1d41281c8690c0,0x1cc82b00d091c0,0x188502981138e0],[20535,20531,20523,1072,1448,928,41,33,156,1,29,772,49,25,9,5,12,28695,17,45,24591,37,260,1048,1332,944,136,13,1076,1560],[0xe6b16a4a0e62906208023000066]),
(0x55183087a60c3807940cc0,[0x4cc5010d708e0,0x543301a871c40,0x4ca6004d720e0,0x3560628e928900,0x4ca400e373040,0x38624942403500],[20535,20531,20523,1072,1448,2,160,5,33,384,800,280,9,21,41,1204,25,1676,28703,49,45,29,24599,1700,1684,1552,136],[]),
(0xd0180c99a18b0801e7b300,[0x10a8684c262800,0x4085106e4b4a0,0x21c110ca023120,0x35c40818a388a0],[16439,20531,20523,1072,1460,672,18,21,10,41,24591,13,45,5,2,144,49,53,29,25,692,1544],[]),
(0xcc180ce1a18c0001863fc0,[0x18e8684822a800,0x2d31c6a121c0,0x21c90808229860,0x1d40299a80b880],[16419,20535,1460,1324,1568,432,10,33,26,29,936,13,18,5,152,37,2,21,1040],[]),
(0x130dc31f806003031863fc0,[0x1cca290080b120,0x250e21467534c0,0x1cce2142853120,0x29c1188eb32000,0x40a72cc33b040,0x250a29c4e190c0,0x1cca2a40e09100],[20523,20519,34,20511,26,18,10,2,24591,37,29,13,5,28695,152,53,49,416,45,41,928,21,1176,1192,1160,136,896],[]),
(0x19418c09e2068cc0671801e,[0x20a11348c48c00,0x350c70c0709440,0x150e004441b520,0x148870d2d02840,0x350e0044b19580,0x31ae38c060a040,0x31a838c060b840,0x15047082a4b460],[20535,20531,20515,20503,816,10,2,13,20495,5,49,17,25,24583,45,37,41,436,416,512,29,144,21,432,404,1176,33,1448,784,53,1684,1672,1536],[]),
(0x454180c87a60cc80671b300,[0x408508ae4b460,0xc4a004ce3a1a0,0x4086892e2a860,0x868684c562800,0x24a07348a42c20,0x297214468ca0,0x29ae3892658460],[20535,20523,20515,1460,416,10,2,136,13,5,45,33,1580,688,53,808,37,536,144,17,41,1448,29,436,512,1672],[]),
(0x454180ce1a60cc0c610331e,[0x2d31d222a140,0x1053848d499c0,0x28ed7006911820,0x28ee10c2b019a0,0x10ae4056662400,0x52550087439a0,0x272214e6a4c0,0x1cca438411b000,0x240d2142b521c0],[20535,20523,20511,20507,692,10,2,5,20487,53,25,21,28687,49,45,17,13,33,37,168,156,180,41,152,1448,928,1316,1424,29,1304,1684],[]),
(0x550cc0e1e1ec0001843ec0,[0x44c40067724c0,0x4486012770cc0,0x587101a870cc0,0x503301cc49c40,0x4c484cd72060,0x467101a662500,0x506181cc3a440],[20535,20531,20519,944,2,20487,5,816,37,25,280,692,1416,9,1052,45,33,29,540,672,24591,53,304,49,17,13],[]),
(0x130f03de060030301863fc0,[0x40a4984e5a0e0,0xc404256e53420,0x1ccc080892a900,0x227292341d60,0x1cce004892a900,0x21c61a5803b420],[20523,20519,34,1696,936,26,18,37,10,2,152,29,5,692,41,424,1176,13,28723,53,49,45],[]),
(0x150f03219180c0f6103ec0,[0x4c75006d13920,0x212b534c03b080,0x24ca3808d43820,0x254d08107299c0,0x254d304a743800],[16439,20531,20523,20519,932,560,2,180,5,53,49,41,29,1436,45,33,808,37,1048,21,13,1588,25,548],[]),
(0x854f0321918080f6183e80,[0x2918946730e0,0x1823481a772840,0x4623998973400,0x4c7025a272860,0x1c623056973400,0x212b534c03b080,0x4023258e1a8e0,0x2a130c448dc0,0x4603998973440,0x80918486730e0],[20535,20531,20523,20519,932,1436,49,53,164,41,5,37,1052,29,300,1,25,800,9,16,520,13,1172,28,776,1668,1284],[0xe6b16a4a0e6290620802320022a]),
(0xa50f0326106030f4183ec0,[0xcc26854c4b800,0xc46604ed4b800,0xc460814e4b0e0,0x86c4a804099c0,0x8614998e028e0,0x31c26808352c20,0x212b534c03b080,0x38eb4902500900,0xc4c305cd51c00,0x38eb4a00509880],[20535,20531,20523,20511,1436,2,41,24583,53,49,1052,25,33,29,432,5,37,9,808,13,272,540,1292,1304,692,908,24615,1328,940],[0xc6b96731441511001a423000065,0xa6b967314416110048c230000a9]),
(0x640c8306619ef0f00003fc0,[0xc413992e43400,0x2c11d0458cc0,0xc47480ce6a020,0x18e070c8263420,0x235a0e233120],[20531,20511,26,20487,2,18,10,24591,5,49,29,28695,152,1408,33,24631,172,1560,45,37,21,13,53,944,1424],[0xd7314b4a0e618820290216010c3,0x57118d5a928398620801de0220c]),
(0x1150f03219100c0f6103ec0,[0x46d31d8970800,0x4c919d4d70800,0x4ed1012c71860,0x44a3998970c00,0x212b534c03b080],[20535,20531,20523,296,1204,2,20487,5,53,932,9,29,560,784,1424,25,1048,37,1064,904,13,1328,176],[]),
(0x1540f03219403023186331e,[0x4c92814d710e0,0x4e9201aa714c0,0x48a3998971400,0x4e4480aa734c0,0x15ac384445a400,0x4a770089331a0],[20535,20531,20523,948,1436,10,2,168,5,29,53,28687,41,37,1180,560,33,25,1040,804,17,24599,21],[]),
(0x500cf03219180c0f6183fc0,[0x4034998e128e0,0x34eb4a06511880,0x1cc9185ae40800,0x1927081036a840,0xce1588cc035c0,0xce08d2c51c40,0x18275384818120,0xc4169d8672c00,0x390b334a2224e0,0x25462a02d03880],[20535,20519,20511,20507,18,28695,10,2,53,37,24591,13,25,21,5,164,41,33,29,800,49,820,808,1152,45,1456,688],[0x7699cc52d2818820290216023c0]),
(0x700003c78660c3c31863fc0,[0x2d58ce832840,0xc4b0050e4b540,0x86d5052642c00,0x40a10cee33560],[16439,24627,436,10,944,26,34,2,18,1204,13,24619,37,5,29,152,1580,21,49,45,41,53,1576,1288],[0xe6b16a290624a0e608023400414,0xe6b14b188a44a02039823400811,0xb539ac4a0e62906208023601c00,0x1701ac5a928188e62901bc0200f,0xe6b16a188204a0e629023802015,0x74254e188205998d29020c02017,0x7425ca08062598a463420c0201d,0xc7354b29128398201881d2020c3,0xc7356a4a0a4398620801d20230c]),
(0x600d03078660c3c31863fc0,[0x86e02daa4a020,0x28cd49d000b080,0x40e128eb61860,0x2dc30812a43040,0x29c110ccb3b400],[20535,20531,1332,1200,34,26,2,18,10,936,13,53,37,29,416,5,49,152,41,21,45,1568,948,1688,28695,1536,1672,136],[0xe6b16a188204a0e629023a00015,0xe6b16a290624a0e608023c00017,0xe6354b188a44a02039823c0001d,0xe6b16a08128398a418823e00055,0xe6354b4a0203986229023e00115,0xa694c46392b080e810c20600145,0xe6b16a188204a0e629024000415,0x86b16a188204b8c721424000815,0xe6b16a398a44a06208024200c10,0x86354b188a44b82031c23c00c11,0x86b16a290624b8c708023c00c14,0xe6b16a4a0e62906208024400c30,0x10398d4a16a188a43981c001803,0x831dcd080625a4a462820c01811,0xa338e8634a4080624ac1a401901,0x1701ac5a928188e62901c00240c,0x8399ae188205a58a29020c02414,0xa719072918d0812b1881a402444]),
(0x30c303c60600c3c31863fc0,[0x86d5052642c00,0x40a188ce3b560,0x2d58ce832840],[20535,20527,948,26,1196,34,18,2,10,29,152,37,13,21,53,45,288,41,424,5,1424,172,1288,1204],[0x642dca0806249ca46b020c00c11,0x642d4e1882049dac29020c00c14,0x9431cd5a8a43986208021800c30,0xe62daa4a020188a43982440140c,0xd7316a4a0e62906208024401803]),
(0x20cf03c60660c3c31863300,[0x40b3954e19880,0x9645052640c00,0x2a72cc339040,0x10ae081064ace0],[20527,20503,18,20487,2,34,24615,5,26,10,21,37,13,24607,29,416,684,45,1688,1424,136,41,672,384,49,1168],[0x7331cd290620816a4a018a00833])]

set_option maxRecDepth 9999 in
private def da_14_9 : Ds := [
(0x3800e60cc03e60070effc00,[0x11231050d3b800,0x25073088128c00,0x346e004ec41040],[16439,20519,1588,1060,30,304,6,2,33,14,24595,9,17,22,28699,25,49,41],[]),
(0x3c00b306601e30f0061bfc0,[0x4035a1ae13120,0x869080eb33500,0x246e404eb30800,0x86d404ce3a400,0x50e00d6d62440,0x40810d8e5b520,0xc4d484ce3a000,0xc496b827400c0,0x92038c2d438c0],[20535,20519,1588,932,26,18,2,10,176,37,5,49,29,28695,41,45,24591,13,1196,33,1176,1424,53,180,1312,1680],[0xd72506208203b0ab50c23e00115,0xc72506208203b5651a823e00215,0x6531ae59ca4081091881a400704,0xe6b16a4a0e62906208024600740,0xe6b16a4a0623982029024800a11,0xa725644158d0806231c20a00a41,0x9439ac5a8e62906208024a00f00,0xa7358b424a4398201881d603003]),
(0x380cb306621830f0061bfc0,[0x2d4c484a823800,0x5096006a13960,0x244a400cb38c20,0x5285006c13960,0x2d8a404a923800,0xc49720e133400,0x4083256362840,0x2d4c480a821820,0x2462404cb3b800,0x288962ce131400],[20523,20519,24631,1588,932,26,18,10,2,5,168,41,37,29,49,28695,45,1196,1696,1304,384,1176,33,684],[0xe6b16a4a062398a408024c00017,0x66b16a4a0623b88508024c00314,0xe6b16a4a0a43986208024e00b10,0x52358e5a862399280801cc00e03]),
(0x3060e61c040e60070effc00,[0x11231050b3b800,0x44b4818473460,0x1069589013b800,0x1163300254a1a0,0x409589a373080,0x1069004eb43840],[20535,20527,1076,30,300,6,2,22,14,17,33,540,9,1536,53,812,24615,1036,49,41,45],[]),
(0x2cc0b306661e00c0061bfc0,[0x200962c6510480,0x869004eb33500,0x246e004cb38900,0x24483982500c80],[16423,20515,24631,1588,932,26,18,10,2,21,672,33,13,164,29,28715,5,45,53,49,41,37,416,1688,1552],[0xe6b16a4a062398a408025000314,0xe6b16a4a0a4188e608025200334,0xb72507329ac188202901a40034c,0x9418ea7356c2902018824600370,0xe6b16a4a0e61882029025400a41,0xb73589520a4188e60801ae00b03,0x73296c735282906208021400b30]),
(0x21e0e61c043e60070e39c00,[0xc8e3a025124c0,0x10695810239420,0x449581a473060],[16403,14,20527,24631,780,22,17,1076,30,45,6,2,25,308,9,33,41,1324,816,1704],[]),
(0x466201f3033198070effc00,[0x440734891ad40,0x80d2052e50d60,0x82072d434b480,0x82e581444b460,0x2545134c063820,0x82b481c46a860,0x106712d0163800,0x292e0358231420,0x106e02d8241c20,0x223ad434b480,0x2d1896971140,0x254c104c32b400,0x4022b48a1ad20,0x44920da752c00,0x2545104c363400],[24631,24627,1460,38,1328,30,22,2,6,14,1068,9,49,292,41,1548,17,1572,33,512,25,796,45,53,1280,1044],[0x762d4d718a41a1220801a80020f,0xb7250523583104073281b800899,0x5735841ad4941cc20801dc00998,0x93a1c4198ac5356208020e009a8,0xd639652250730c4a0801d20101b,0xd5b98311cc94148a0801d201603,0x9720ed5b1462906208020e022e0,0xb425c100c4d614873281b802621,0x5635c73250b510620801dc02660,0x6715ac590683a9220801ce02807,0xa4a1c31040c69cc522c1ae02821,0xa72127331a100c4522c1ae02881,0xe6b1652292838c41018256028a1]),
(0x2c01f026000e073871c1df8,[0x82868166730e0,0x1cc8689414b800,0x212b534c03b080,0x40869d62638c0],[16439,20527,1332,300,6,2,26,24607,692,18,14,9,24611,29,37,24627,24615,49,33],[]),
(0x2c61a624000e0787c0ffc00,[0x827581a473060,0x1067581424a020,0x106b0892041dc0],[16431,20499,14,24631,1332,300,6,2,812,22,41,24607,17,9,25,53,1036,49,29,37],[]),
(0x2a831800fc0f18678ec6000,[0x82020d2c339a0,0x440234a34b980,0x34836090153800,0x40c289ae21920,0x11ac50c2710100,0x3083081023b9a0],[20535,20531,20499,14,20491,6,2,9,29,24619,17,932,24615,41,820,640,33,276,28707,37,49,1300,25],[]),
(0x4b0303039c87304f1e03300,[0x40d6104e198a0,0x10ad3050253000,0x148d3050e53000,0x4062146e4b580,0x182e6146710080],[20535,20507,920,180,2,18,10,20503,21,5,29,24591,640,25,13,1288,33,692,424,41,49,53,664,680],[0x7339ac5a92829062080258012c0]),
(0x331832c6087b0430783fc0,[0x2d8d304a923800,0x21476946c13880,0x40b1a58e688c0,0xc96046d13960,0xc496194169c00,0x40962c4e199a0],[20535,20531,24623,24619,816,18,10,2,1076,49,416,5,13,53,180,29,920,45,1704,1032,33,21,1316,684,37,1696,1204,1664],[0x973588398a41894b08019a03007,0x451dac49566188204381fa03101,0xe6b16a4a0e62906208025a03103,0x921d8d321c35142012c1e403111,0x93a98d42dc6188a40801f203130,0x7735885a926188a40801ca03803,0x921d0d331c35142012c1ee03811,0x24298d4adc73142020c20e03830]),
(0x2c1982360278c73860031e,[0x524680ac71960,0x40962cae311a0,0x486581cd2b120,0x102b6144668120,0xc482a9ae618e0,0x8b305cd61520],[16439,20531,20507,20503,1460,940,10,2,180,53,5,49,13,404,25,45,24619,41,436,560,29,24615],[]),
(0x28d982360278c73a00031e,[0x94768cac71900,0xd4d388cc71500,0x40b310ee61520,0x4856012732dc0,0xc482a9ae618e0,0x31c722c6043420,0x102b6144668120,0x19c54906113400,0xd42720cc2b4e0],[20535,20531,20511,1204,432,10,2,53,156,25,5,13,768,21,776,37,24623,41,560,648,152,404,936,24619,1680,1700,1460,1536,49,1688,532],[]),
(0x2b19823c00f986786001d8,[0x52d100cc71560,0x446581cd2b120,0x8ae0246b39820,0x5226acac33800,0x4466012d2adc0,0x4026acce2a580,0x24cd1054b41400,0x106a620ad31dc0,0x1143720cc2b4e0,0x38c220d27028a0,0x8ae4846b39800,0xcee2a98612080],[20535,20531,20507,20503,916,2,24583,53,1436,25,284,9,5,41,1332,21,17,536,49,432,13,776,1192,656,37,268,148,560,45,1068,1544,1444],[]),
(0x41e181fcc0c06067ce001f8,[0x254e3a02413460,0x80d3052e51560,0x4e58525534c0,0x82072d464b4a0,0x440734a932d40,0x28cd49d000b080,0x25a77280408900],[20523,38,24631,24603,22,30,14,532,6,2,17,41,292,25,548,28723,9,780,49,1280,53,28707,33,1292,1708],[0xd73127304031214b2901ae0060b,0xe6b1673292520c4102025c02681,0x57358b5250419cc208025e02780]),
(0x1a019823c00f1867ce001f8,[0x18ad484821b800,0x102b6144668120,0x82968165730c0,0x82d2816e624c0],[16439,20531,20507,22,944,1180,25,564,14,49,17,6,2,9,24587,29,532,45,24623,41],[]),
(0x1a819823c00f18678e001f8,[0x80d2996e62420,0x40b2a5ae61840,0x102b6144668120,0x440734ab49980,0x806584ae4b1a0,0x31cd3a02402c60,0x15c63a8440a460,0x44072ccc2a5a0],[20535,20531,20507,944,1436,14,6,2,536,17,29,49,9,24587,1536,1548,45,276,564,1180,53,532,25,652,41,304,37,33,640],[0xa4b8e65a0ad6106208022a00740,0xa6b168398a97106208022a02d00]),
(0x2a019823c00f1867ce001f8,[0x14cd4848053840,0x82968165730c0,0x14cd1054e22400,0x102b6144668120],[16439,20531,20507,22,944,308,6,2,25,14,17,9,24595,49,29,932,28719,532,45,24619,41,24615],[]),
(0x2b018c21e0870c73666001e,[0x10ad3054c12400,0x9aa60ca723900,0x10ae0046613520,0xd4d3a08c2b840,0x34ae1282801060,0x31cd3a02202c60,0x148d4844e19800],[20535,20531,20503,18,49,21,10,2,29,13,5,53,180,648,45,41,176,932,25,920,400,1544,33,1664,37,1440,784],[]),
(0x2e019823c00e1867ce001f8,[0x19a5104891b800,0x18ad488811b800,0x80d584ce2a580,0x1163300254a1a0,0x18ad4814223820],[20535,20531,20519,560,14,30,1060,22,25,6,2,17,780,37,9,308,1180,53,28719,41,33,532,45],[]),
(0x38019803c00f9867ce001f8,[0x406589ae2b120,0xc8e41ccc2a9a0,0x212b534c03b080,0x14ce484801b440],[16439,20531,20507,22,1300,308,6,2,49,30,25,14,9,17,28707,33,45,532,1076,24623,41,28711,560],[]),
(0x4301832c6087b0430783fc0,[0xc496194169c00,0x266a58272c60,0x246d3054b13800,0x86d3050053920,0x25a3005c652c40],[16439,20495,10,24627,13,18,5,21,2,41,45,53,692,436,29,49,37,1460,1316,1424],[0xa21dac4acae188204181fa0210d]),
(0x420d832c6087b0438183fc0,[0x8676a8040a500,0x267098359d20,0xc416a4e6029c0,0x182e48d8d58040,0x38ec1810628820,0x214e2146c134e0,0x35ca324a322c40,0x92d00dc8504c0],[20535,20511,1460,412,10,18,2,684,13,53,136,29,5,45,21,1032,49,25,816,416,1316,37,41,1688,896,1672,436,33,1072,1192,1560],[0x86ad8e3a5460806221419200e01]),
(0x42c1c02f00266c0c1898f1e,[0x52b391ac72000,0x48b4018d71d20,0x250d2054b71c00,0x1d0e2054c32400,0x20e96114169400,0x38ec514830a0c0,0x20ee484ad31000],[20535,20531,1076,944,10,28687,2,33,24583,53,5,1044,41,816,24615,1048,37,29,800,656,1308,936,1416,672,796,45,1316,820,1196,1688,1672,1544],[]),
(0x42c1902360278c73860031e,[0x48b3258d71400,0x52b291ac71800,0x102b6144668120,0x10ac485cb39800,0x868328ed615c0],[16407,20535,1460,1300,404,10,2,24583,21,13,5,49,1536,776,29,940,17,45,540,25,432,680,24615,1696],[]),
(0x63018c21e0878c73666001e,[0x15a44846613800,0x10ad3046913800,0x4066956963880,0x148d3254113800,0x15a4004461b920,0x4066a5855b880,0x212b534c03b080],[20535,20503,18,24627,10,24591,2,21,24583,13,5,784,28707,49,920,25,180,37,648,53,1440,45,400,24619,41,1192,1668],[0x449d0d328ab0818e10c1ee02035,0x7719ac5a9282906208025c02630]),
(0x30e23e003f803f3f0e38000,[0x1483104ea33800,0x10650896e3a800,0xc86105603a8a0,0x10a35096133800,0x1cc82ada34b880],[20503,18,14,24631,24623,34,26,6,2,308,21,908,1568,9,53,32807,29,49,45,1664],[0x8531a93156e1040419c20e00079,0xb539ac4a0e62906208025e00c38]),
(0x28c9b2364278073a00031e,[0x18a950c2d03840,0x24ce2046b11400,0xc4a498ee415a0,0x24ae0046b11880,0xc45428ce4b4e0,0x3560628e928900,0x39a962c6112080,0x24ae2046b11800,0x18a91880d0a9c0,0x94568ce9438c0,0x94d2b90931c60],[20535,20519,20511,820,1436,10,2,156,53,37,5,13,436,29,21,680,1304,25,41,768,17,152,1708,1588,420,33,28707,1712],[0xa7316d49cc52206208024c00470]),
(0x2b09e23c40f806786001d8,[0x522680ac71960,0x52d100cc71560,0x19250808e1b440,0x522680ac33960,0x2402219630b4a0,0x24465846d2b800,0x8ae4806b39820,0x39ac2282701900],[20535,20519,20507,20503,916,2,24583,25,9,13,284,1332,53,548,1576,21,5,17,37,392,640,148,45,1328,776,1196,1700,416,1300,1680],[])]

set_option maxRecDepth 9999 in
private def da_14_10 : Ds := [
(0xac09b236427001f1e98c00,[0x40410d8e5b520,0x86d204cc52400,0x40d2096e62460,0x40d4896e61060,0x1945709093b460,0xc456b88648540],[20535,20519,932,436,10,2,24583,13,29,17,520,28707,37,820,21,45,424,1552,25,49,1288,53,5,400,41,1176,1672],[0x5239ac5a92839862080260002b0]),
(0x2a009e23c40f0067ce001f8,[0x19251048d1b800,0x14cd4894123800,0x440735664b0a0,0x102b6144668120],[16439,20519,1588,1328,548,14,22,6,2,304,25,17,20507,9,28719],[]),
(0x2b008f21e4870073666001e,[0x4062918e5b520,0x10ad3044c52400,0xc4a214ee425a0,0x1489688ce0a860,0x94e215093b460,0x148d48141119c0,0x148d10c0e0a540,0x148d3044e52400],[20535,20519,1588,1328,18,20503,10,2,21,420,49,41,29,5,784,37,13,664,680,180,1576,920,1296,53,1664,1068,1440],[0xa7316d49cc8188a408024e00470]),
(0x2a809e22c40f001f3e39c00,[0x8296816373080,0x44d4818472c60,0x1069688c12b800,0x106d4894133800,0x212b534c03b080],[20535,20519,1076,932,14,20499,6,2,268,820,1328,17,24627,652,37,53,1292,24623,33,29,25],[]),
(0x2e009e23c40e0067ce001f8,[0x19a5104891b800,0x14cd4846053840,0x212b534c03b080],[16423,20535,1588,1328,292,6,2,30,22,25,28707,33,37,9,768,17,14,564,28719,41,45],[]),
(0x500c8f21e600c0cc679801e,[0x10aa68c2602440,0xc4d290ce3a920,0x148a4004e1a420,0x86a494c03b480,0x29539055b080,0x10aa6882e02460],[20535,20523,1460,1196,26,28703,18,10,2,21,680,53,45,5,1160,37,33,420,13,29,692,1444,24611,1280],[0x17354062c624a0e629021e02b00]),
(0x63008f21e4878073666001e,[0x152d1882a03880,0x148950c22039a0,0x26695895b880,0x24ad3106113800,0x352510c2a03880,0x15240046e134c0,0x1163300254a1a0],[20535,20519,20503,18,24619,10,2,24591,21,13,24583,25,1576,1160,37,1444,53,5,1664,1068,784,45,1328],[]),
(0x13e23e203e003f3f0e38000,[0x10aa104e333800,0x15433104b080e0,0x8012158e6a860,0x15443982b03860,0x28a3208e133800],[20523,20503,18,14,24623,34,26,24607,21,6,2,24587,9,45,53,37,29,49,1420],[]),
(0x18e1c1e63800c0f80001df8,[0x1d461902c138a0,0x102b6144668120,0x1cca1904503980],[16427,16415,26,20519,1688,1460,29,280,6,2,41,37,676,21,18,9,1312,14,28723,1292,33],[]),
(0x1500b00dc10f070001c1df8,[0x80d41d61619c0,0x212b534c03b080,0x440721a65b0e0,0xc8c4b50e51ca0,0x4486b8cc3ac00],[16439,16435,16419,1460,1196,304,6,2,33,29,37,928,21,53,24619,9,18,24599,25,808],[]),
(0x1700be1e3c0e00380001df8,[0x19272144a03860,0x102b6144668120,0x4403a5a663900,0x18ee20c0a124a0],[16423,16415,26,20535,1304,1576,29,676,18,14,49,9,6,21,308,53,2,41,32815],[]),
(0x30fff00000003f3f7ff8000,[0x10a21ad8170140,0x40a6156330880,0x8850814372d80],[12335,42,24599,18,14,10,6,2,34,30,26,1192,37,28723,21],[]),
(0x4c030008fdc01fe03effc00,[0xc820050a731a0,0x61411a272980,0x40d4098428d40],[16439,16435,24619,944,26,22,14,10,6,2,24595,948,49,17,41],[]),
(0x49830010fbc1801f3effc00,[0x106d6094172400,0x86c5048973400,0x88a6852073060,0x212b534c03b080],[16435,20535,20519,1076,30,1316,37,1448,560,14,10,6,2,33],[]),
(0x70000fde07803f3f7ff8000,[0x106128960539a0,0x142d5106072c40,0x44050dab310a0],[16439,24623,42,1576,692,18,14,10,6,2,36903,34,21,30,26],[]),
(0xe03800b013e1f1fc0ffc00,[0x8160d6d71c40,0x88c5802d71c60,0x102072d8369c40,0x212b534c03b080],[16439,16435,20527,1072,928,1332,53,820,22,45,29,32807,14,2,17,24595,24583,10],[]),
(0x67018030007e3f3f7ff8000,[0x106d588a173000,0x148c6896170c00,0x212b534c03b080],[16435,46,24631,1068,30,26,38,1332,49,18,14,10,6,2,24599],[]),
(0x7800700e007e3f3f7ff8000,[0x144c0106173560,0x106d588a173000,0x212b534c03b080],[20535,20531,46,1324,38,30,26,49,1076,18,14,10,6,2,24599,21],[]),
(0x60001ffc00fe7f7ffe00000,[0x1483088c073560,0x1163300254a1a0],[12343,24623,1332,38,34,30,22,18,14,10,6,24603,2,25],[]),
(0x7000e003f8fe7f7ffe00000,[0x8cc08ca073480,0x4653004c73480,0x212b534c03b080],[16439,20531,1204,34,30,1456,42,25,22,18,820,6,14,2,10,45],[]),
(0x7fc7fcffbffff000000000,[0x148708cc870800,0x212b534c03b080],[24611,30,26,22,18,14,10,6,2,41015,41011,41007,1200,1316,33],[0xe6b16a4a0e6290620800ac001ff]),
(0x3c0cc0b9d78438c066001e,[0xd27688ac23960,0xc8604ad23940,0x4066a8ae22180,0x5066a8ac23800,0x28cd49d000b080,0xce962cad23840,0x286288d299c0],[20535,20531,20503,18,24615,10,2,176,49,21,5,13,400,53,28715,144,1564,1560,1672,1536,1076,920,24603,41,45,432,33],[0xe6b16a4a0e6080a418826203005,0x27358b52507080c520c26403c00]),
(0x131e3e183e70c0c00001df8,[0x25073088128c00,0x82e50127430c0,0x10a372d074b4c0,0x106b494ce3a1a0,0x1483734e832d20],[20519,34,20511,26,24599,18,14,6,2,21,9,24587,37,29,672,664,1152,1164,896,53,280,288],[0x87358b399492906208026600cc0,0x862dcd524e62906208026603300]),
(0x4300cc0b9d78438c066001e,[0xc476a58472ca0,0x11a54b8070a060,0x102b6144668120,0x40671148634a0],[16439,16407,18,24627,24615,176,2,21,10,24591,5,13,53,28719,49,1324,41,45,916,796,25,37,1460,432],[0xd7316a4a082080a719826202035]),
(0x1f00f1efc00e38000001df8,[0x4023a16e6a4c0,0x212b534c03b080],[16419,30,26,24631,24619,308,6,2,33,18,14,9,24599,21,664,32819,1456,41,1024,24615,37],[0xe6b16a488203150419c264001c9,0xa4b16e6a0e629062080266007c0]),
(0xbc0ec0de4e60c43066001e,[0x148d3a02302440,0x148e41c2302440,0x1cae120ca49060,0x148e3250119c00,0x182e49167600a0,0x148c4986111c00,0x24ae3050b39000,0x2e499846aca0,0xd027288c29da0,0x14e8324401b880,0xd0e5088c29da0,0x4c072cad22580,0xcb225cd61420,0x10ae11d2809860,0xd07688ac23940,0x148871d2301840],[20503,18,24631,10,2,21,13,5,400,640,648,29,432,180,37,1184,920,33,25,144,41,1664,45,53,1324,1448,1444,1696,1308],[0x94296c714ed08086188188000f4,0x1021ab53989188a439825c002f0,0xa4a18b3b9a60806221418800331,0x57116c6a9283986208025c003b0]),
(0x10150c26060053ac2760f1c,[0x358a48c2532ce0,0x216c2052673400,0xca75a54c709a0,0x4c46214b701a0],[16439,16435,16431,24619,53,49,45,13,5,37,9,424,816,556,1060,1,304,300,1184],[0xe6b16a4a0e6290620802680380a]),
(0x20c10c26060053ac2760f1e,[0xd2569d6a73040,0x3560628e928900,0xc49734a75a980,0xce56254b73440,0x25cb3898543460],[16439,16435,20527,1332,24615,168,2,53,10,5,24591,13,41,45,24611,49,24607,37,33,17,796,176,28695,21],[]),
(0x60150c26060053ac2760f1c,[0x298b3046413400,0x4085116d638c0,0x4c4621ab53800,0x4085198d5b880,0x5006916a638c0],[20535,20531,20527,1332,53,49,41,45,5,13,29,25,9,1,21,17,37,33,436,432,428,424,1668,1284,1184,796,920,532,656,256,1060,8,1540,1412,1676,1548,1420,1292],[0x8519250b98468c0712c224001a1,0x8524c57046d2304b01c22400254,0xe6b16a4a0e62906208026a00c0a,0xe6ad8a4a0a43986208026a0140a,0x10358e20928398ab1a826201805,0xd6394b39928184450102680180a,0x1735805a928398a418826201b00,0xd7316a4a0e6290430042680240a,0x1681cc4a0825a8a719826202430,0x16b80c4a16a208a7198262024c0,0xd5b98a4a0a41844701826a0280a,0xb6b98a4a0a4184e230026a0300a]),
(0x305308c6060053ac276421e,[0x156d10c070a920,0x156a48c2703840,0x154b38c2903840,0x156a4882703860,0x40a418ae5b480,0xd275898a6b8a0,0x2d452006813820,0x35c561c2301920,0xce9509ab638a0],[20535,20527,2,53,45,41,29,9,21,37,5,49,33,17,148,13,424,1196,1060,1552,1308,1304,1292,1676],[0x262c20695c44286931c23000291]),
(0x309708c6060053ac276431c,[0x2960690462b020,0x14b310482b820,0x156a48c2703840,0x154b38c2903840,0x16a410462b820,0x16a404a613880,0x154b388090b860,0x1106585ca601a0,0xce9509ab730a0,0x11aa418605b020,0x8ab3a40c53860],[20527,20523,24631,24627,45,41,17,13,49,9,5,53,37,33,552,1184,1068,29,25,920,1544,148,256,644,1552,1676,808,21,1,1308,180,1444,560,304,1424,1420],[0x56a4482302e5a80638c1f000c13,0x6424a20b88d5a80c38c1f800c15,0xe6b16a4a0e62906208026c00c18,0x40052742cca615cd10c26c00c1a,0x4081275a1461b8a26b026c00c1c,0x1480e41b8cd4304b5141ee00c23,0x102487699c32898a5a01ee00c25,0x64a045691c11814762c1f800c2a,0x54b448611c11814732c1f000c2c,0x65a1cd290406046a3a41ea01c0c,0x642dcd2140248c275301ea02c12]),
(0x5030a827060058873039dd8,[0x44b3818d72920,0x110560daa72cc0,0x4475814d73120,0x10cc6a06b515c0,0x25a7584a243800,0x212b534c03b080,0xd8851165138c0,0x18a4539ac41c60,0x4407258d52ce0,0x2b3b98d12920],[20535,20531,20527,20523,680,2,176,45,5,49,404,41,33,556,13,948,564,53,1072,17,37,1680,29,25,820,1184,816,1568,1708,796,1300,552,1160],[])]

set_option maxRecDepth 9999 in
private def da_14_11 : Ds := [
(0x5140a82706004c93181cf1e,[0xd0c2896a734c0,0x4875814d73120,0x21a560d263ac40,0xc455a0ce531a0,0x29cc2980209c60,0x15cd308e84a860,0x2b3b88d62920,0xd0b309aa2b980],[20535,20531,948,1072,10,24591,2,156,13,53,1280,5,49,45,1184,25,428,21,676,37,20527,424,41,920,17,176,556,1568,1672,436,1424,1692,1300],[0xe6b16a4a0e62906208026e00350]),
(0x41150c2466006c93c090f1c,[0x5206918a72ce0,0x48b381ac72920,0x1c0a4844d73080,0x256d0050773080,0x4ed025cb53080,0x489700ec6a960,0x212b534c03b080,0x28e41b805089a0],[20535,20531,1332,1456,20511,812,41,53,24,1,45,49,436,25,29,256,17,656,24595,37,5,1184,8,24611,1540,168,1284,1580],[]),
(0x42150c2466006c93c098f1c,[0x358b198254a900,0x19026958a72c60,0x48b381ac72920,0x4875a54c73400,0x256c2050773400,0x15aa4188272c60,0x15a85196223860,0xec2044b72920,0x489701ac3a960,0xe46254b13820,0x18656214b6b840],[20535,20531,1332,1456,53,41,49,45,1,21,37,29,1184,8,1432,1668,816,412,1704,1428,1580,656,1700,532,1560],[]),
(0x61508e466006c12c09c31c,[0x903714ea600c0,0x275b94821520,0xcca608a76a1c0,0x10297340c3a960,0x18a3721ac52c40,0x48d0292559dc0,0x112171d6a6b000,0x31075b84419920,0x3560628e928900,0x2da92b98021820,0x38e0189250a140,0x90538cca031c0,0x18a86b84c5a860,0x39ac2ac88484c0],[20535,20531,20527,20523,1068,552,49,45,40,33,29,41,436,1,21,908,37,53,9,692,25,5,148,304,13,1060,8,17,1432,1184,644,944,684,1700,1552,1408],[0x10090a1b1663a4857342300018a,0x504eb3204d7152323023000451,0x12d81239434152d31c23001814,0x15a9a271c05624861a023002228]),
(0xc1508e466006892c09c31c,[0x354321cac305c0,0x154e30c2803440,0x48a580e56a5c0,0x9034b8a730180,0x186d430ab509c0,0x29cd114e3200c0,0x102b6144668120,0x18a3721ac52c40,0x28e1139a520c00,0x10e1725ab53000,0x48d02d453a5c0,0xcc26b90751580,0x102d4ad4c381c0],[20535,20531,20527,20523,296,1160,45,49,808,53,21,9,904,41,29,1,412,13,33,37,692,25,5,17,40,560,1296,148,32,1692,1304,1684,648,896,1588,1460,812,292,908,644],[0xe6b1681194748ca408022200518,0xa635c60a46722ca810022200550,0xe6ad883092351c2029022200642,0xa639a64848b19c402a022200650]),
(0x109508e466006c93c09c31c,[0x35875a46172080,0x25ab3910073020,0x40b390ad72920,0x256d0118743820,0x356c090c743920,0x40b3a4ad53880,0x35882246131d60,0x190e10daa5b0a0,0x10275a54c701a0,0x10e06a5cb53020],[20535,20531,20527,20511,812,684,45,29,49,560,53,1180,9,25,436,24579,17,13,908,948,1564,1304,37,1408,904,1060,148,1552],[]),
(0x114108e466006c93c01c31e,[0x29a560c2659c40,0x218d30d255b840,0x35c75804919420,0x15ca418030ac40,0x1dca490411b000],[16439,20531,20527,20511,812,180,2,49,29,10,13,24591,5,45,53,640,21,33,24619,37,25,17,1588],[]),
(0x11510b241e00639cc0440de,[0x218d305654b800,0x21ac285664b800,0x31a87052659c00,0x218d22c0309920,0x350c7016749420,0x1dca48c020b480,0x19ca4048513000,0x14ca4004d5b820,0x15ca418401ac20,0x39471100909860,0x31014b4c702dc0,0x31064ac24035c0,0x38cc2848d5a800],[20535,20531,20527,20511,812,2,156,45,25,21,53,436,9,29,5,652,13,49,37,41,560,17,33,1184,1048,284,896,1428,1460,1456,1700,1692,904],[0xa004eb3204d7148c48c23000185,0xe6b16829d464906208022400701]),
(0x21510b241e00639cc0440de,[0x5a56014671d00,0x5ac280e672900,0x28c522c030b040,0x5a85018671ca0,0x8642b8e64a960,0x2c299a83a9c0,0x39864900209d60,0x86b5112629dc0,0x39473004c21420,0x19ca4048513000],[20535,20531,20523,1456,2,24583,896,41,13,53,684,21,404,29,280,816,37,5,49,9,1332,1564,1588,1184,33,45,1204,808,1552],[]),
(0x614108e466006c93c01c31e,[0x154d30c2803840,0x1daa4846413800,0x15aa40c2603840,0x1d4d204491b800,0x354560c2801c40,0x354570c2801c40,0x29a77044419400],[20535,20523,20511,20503,1564,10,2,148,29,21,5,49,13,432,45,41,17,25,552,33,24611,53,1204,784,1060,1304,1696,156,404],[]),
(0x8b10b24c6005087c038dd8,[0x4ec101ab72920,0x316d484c743800,0x4e96804b72980,0xed485cb50980,0x212b534c03b080,0x1904715aa62c60,0x39aa4182502c80,0xed4854b13980,0x396d1050a32400,0x31a75848943800],[20535,20531,20527,20523,1200,2,24583,49,37,676,948,29,17,5,41,53,33,812,45,13,1060,25,9,540,1076,816,560,296,1428,1432,1416],[0xe6b16a4a0e62906208027000298,0x3729a23b0c92a08b08021001380]),
(0x8c50b24c6004887c038998,[0x4b384ac72920,0xec1048b72920,0x44b381ac72920,0xe26254b71020,0x256c1010771420,0x212b534c03b080,0x1dc95088060c20],[20535,20531,20527,20523,680,948,49,17,552,37,29,300,53,41,1,21,1168,45,9,816,33,412,5,20,1076,168,1696,13,1560,908,1672,1536],[0x81040c524a37356431c2300028c,0x96b96813147310a308022200384,0xe6b16a4a0e62906208027201841]),
(0xc210b24c6007087c038dd8,[0x8e96846b72800,0x4475814c6b920,0x1dac1008942820,0x4e9689cb62800,0x226254e69d60,0x4075a5ae50980],[16439,20531,20527,20523,424,1164,820,53,49,45,908,29,17,540,41,25,2,24583,5,21,9,692,13,28707],[]),
(0x10c50b24c6007887c038998,[0x4b384ac72920,0xec1048b72920,0x4e2625cb53400,0x256d0050773040,0x4406a4ac52ce0,0x358b3850233920,0x256d0050763840,0x4ec1240b539a0],[20535,20531,20527,20511,812,684,45,29,276,49,53,9,13,392,21,44,41,1,512,17,25,180,5,37,1284,24611,1692,1552,1696,33],[]),
(0x11050b24c6007887c030dd8,[0x258b3850273400,0x4075a54d70980,0x31606a4c772020,0x212b534c03b080,0x25606b1c712020],[16439,20531,20527,20511,812,308,29,180,53,9,45,560,13,49,1160,21,17,24619,5,33,1060,40,37,692,25],[]),
(0x11450b24c6007887c030d98,[0x4075a54d70980,0x31606a4c772020,0x258d005c241d60,0x3562624a772020,0x25ab384a040980,0x258b385a243800,0x4e26254b701a0],[20535,20531,20527,20511,812,24,29,53,436,1,17,49,9,268,168,41,560,45,25,24619,5,24611,37,276,692,1692,1184,16],[]),
(0x12310b24c6007887c038dd8,[0x358b218054a900,0x356c2a024038c0,0x258b385026b800,0x358b218054b900,0x18a45a06c539a0,0x2dae484c22b000,0x52c101aa5b8e0,0x35064aca023980],[20535,20531,20527,24619,2,24583,53,5,21,17,49,1664,33,45,1564,168,684,816,1060,25,37,180,1552,276,1560,9,560,300,1184,1304,1036],[0x2424c52358e3a86b0041f803841,0x2635cb4a8c5391030801ee03940,0x1425405b1c4314ed18818803b00]),
(0x20950b24c6007887c0389d8,[0x1d4d0046920980,0x11aa418e573060,0x11a850d8571cc0,0x4b384ac72920,0xd456904871cc0,0x4e9701ab12980,0x190568d6a63880,0x19056916a73060,0x4b3a4ac53820,0x258b3850273400,0x3587310234b900],[20535,20531,20523,49,41,53,29,25,13,37,33,21,812,17,912,180,5,1700,1184,392,1332,1668,1280,20,1552,808],[]),
(0x28910b24c6005887c038dd8,[0x4ec101ab72920,0x4e26014b73520,0x11a850d8571cc0,0x34ec1902602900,0x19056916a73060,0x4075a54e68980,0xd456904871cc0,0x40c11dae5a920,0xed4854b13980],[20535,20531,20523,680,180,2,944,49,29,532,53,5,1564,392,24587,13,812,41,17,1076,37,25,560,676,1300],[]),
(0x61050b24c6007887c030dd8,[0x9aa49c602b820,0x9aa484a01ace0,0x284728c040b9a0,0xc853b4c243940,0x9aa484602b8e0,0x28e220c25039a0,0xda47154638900,0x4e07244b53580,0x94d004a91b8e0],[20535,20523,20511,20491,24627,560,53,41,9,1416,684,33,17,29,21,1700,1280,5,908,13,276,268,912,1668,180,168,1284,1204,40,1564],[0xd7316a4a0e62906208027200231,0x8639ab524a62040219c1f802486,0x8124c52358e3a86b0041f80248c]),
(0x8551c24660028c36060c9c,[0xe66254b70820,0x4cb381ac72920,0xec305cb12920,0x240c22ce8119c0,0x10a2339001ad40,0x31274382302c40,0x212b534c03b080,0x26724e453160,0xc17248c52ce0],[20535,20531,20527,20523,552,948,49,9,296,37,29,41,17,412,45,44,1,53,13,25,1160,5,168,24611,21,40,20507,664,908,432,1696,1428,788,1548],[0x660d640b54e3a4a8100222003c0]),
(0x29411c2466002cc36060cde,[0xdaa408e4730a0,0xda85098471ca0,0x4e66014b73520,0x29ae10c2401ca0,0x4075a5ae530c0,0x1dac3046942800,0xea485ab638c0],[20535,20531,20523,1456,10,24591,2,904,5,13,684,41,168,180,548,53,1180,49,29,37,920,788,1076,796,1580,1296],[]),
(0x4c12c2706006c831898f1e,[0x316d40c264b840,0x2564685072b000,0x25646850773000,0x1a75a5c453020],[16439,20531,20527,20523,552,820,10,2,13,436,5,49,41,24583,25,29,45,17,53,920,544,33,21,1204,28695,176,428],[0x46a9c5620e95982018821c03240]),
(0xc812c2706004c931898f1e,[0x2d8d4846413800,0x1a7584c953080,0x1d4e204c92b400,0x8d4ad4c3b820,0x5c4600e953560],[16439,20531,20527,20523,1200,820,10,2,13,424,41,5,49,24583,45,676,53,37,29,532,17,25,21,428,920,33,1172,1424],[]),
(0xcc12c2706004c831898f1e,[0xccd4094b71580,0x40d4acee51180,0x316d40c2603840,0x40d21d6e62540,0x2564685072b000,0x31ab30c2803840,0x4075a5ae53080,0xcce6b0ab52040],[20535,20531,20527,20523,1200,10,2,424,13,41,676,53,21,176,5,49,29,33,25,948,428,1040,24595,920,17,1424,45,544,1692,1172],[0xc7356a4a0e53106208026e012c0,0x83992e22daa61462080254030c0]),
(0xe812c2706004c131898f1e,[0x48d4814c71d60,0x2d8d4846413800,0xccd4094b71580,0x18a868cec4a840,0x40b391ae62920,0x38ea414030a4c0],[20535,20531,20527,20523,1200,10,2,424,45,1068,820,37,920,13,53,5,49,168,1424,1052,41,25,17,564,1172,676,29,21,428,928],[]),
(0x10152c2706006c931898f1c,[0x2d8a4846413400,0xcc26a14b71580,0x4806a54c71d60,0x218d119255b860,0x31626a00672460,0x256d0110763820,0x218373565124c0],[16439,20531,20527,24619,49,53,5,25,29,45,13,21,564,41,1460,1,692,656,9,948,920],[0xb7358a4a0a1008c438c26c0380a]),
(0x20512c2706006c931898e1e,[0x354c2980809c60,0x5246816a730e0,0x18ad120ec53860,0xc485198d5b8a0,0x18ad10cec53900,0xd067098a6aca0,0x35c85152361cc0],[16439,20531,20523,49,41,53,5,13,2,21,33,436,9,428,29,45,17,180,796,1420],[]),
(0x20552c2706006c931898e1c,[0xd026996a730a0,0x218d10d2572cc0,0x19a560d423b900,0x15426988871c60,0xd026956a638c0,0x18ad120ec53860,0x212b534c03b080,0x1c462d4938820,0x18ad10dcc3a900],[20535,20531,20523,20491,1204,424,9,49,41,1060,53,40,1,37,33,796,45,24623,25,24607,1588,13,168,1560,1292,532,656,256,21,672,1540,180,1712],[])]

set_option maxRecDepth 9999 in
private def da_14_12 : Ds := [
(0x20712c2706006c931898c1e,[0x5246816a730e0,0x52d2018a72ce0,0x1d4d204c92b800,0x52b3818a6b880,0x18a870dac3a840,0xed5854c31120,0x8665b8ac51100,0x31cb320030b440],[20535,20531,20523,20499,1076,10,2,168,53,49,13,5,400,41,17,816,1288,33,29,656,37,1696,920,1332,24623,424,1684,432,548,45,1560],[]),
(0x24512c2706006c831898e1e,[0x52d2018a72ce0,0x5246816a730e0,0x1d4d204c92b800,0x29ae3142201c60,0x9032398a32ca0,0x1daa484c42b000,0x31cb30c2803440,0x396c4082601060,0x40d239874ad40],[20535,20531,20523,552,436,2,24583,49,816,53,25,33,296,692,17,1040,45,304,24623,29,1700,5,920,37,1292,1712,428,520,21,13,544],[]),
(0xa4128e49e0043ac816431e,[0xca9688ec72960,0x544680e8714c0,0x2d8d48cc543840,0x8ad48d4c71d60,0x212b534c03b080,0x154e6882b01c60,0x190d2016a63820],[16439,20523,20503,24627,560,436,10,21,2,5,180,53,1168,13,49,17,1428,41,37,1076,24607,552,812,29,1172],[]),
(0xa512b24e60048a3811c0de,[0x4a9680ec72960,0x4ad4814c71d60,0x2d8d484c543800,0x28ee10c2601480,0x28ee1880609480,0x2dac2850933800,0x212b534c03b080,0x8877290549860,0xd42718a83b480],[20535,20523,20519,436,808,2,164,41,676,37,9,21,560,24627,53,13,5,1428,29,1076,45,292,1552,17,812,1172,24607,552,1304],[0xe6b16a4a0e6290620802740082c]),
(0xa912b24e60058a3811c0de,[0x358a418030ac80,0x40562d4e3b520,0xd42698e82b880,0xd42690a83b8c0,0x190d1118a5b860,0xc4a410ed2b8c0,0x190d10d6a63880,0x358e320030ac80,0x19a8511825b860,0x19a850d6263880,0x28ee1880609480,0x28e5208060b860,0x14ea4804b1b820,0x28a730c040b440],[20535,20523,24627,2,41,53,5,13,33,9,37,436,25,21,45,812,808,560,652,1160,1184,1552,1676,540,49,684,29,17,292,1428,1432],[]),
(0x113128e49e0053ac810431e,[0x48a680c5720e0,0x1caa6846413800,0x2d2c70da641440,0x48d50105718e0,0x2d8950d0569840,0x87429c569820,0x2d8970d0569840,0x256c28d076b840,0x2d8e10d0569920],[20535,20511,20507,692,1180,10,2,152,53,29,13,408,5,25,1588,24619,41,17,33,560,1428,49,1708,1060,1684,412,776,812,1552],[0xd720c5230eb5246208027400294]),
(0x129528e49e0053ac816431c,[0x14e2044829cc0,0x48e501a5418e0,0x280e29cc320440,0x1cae0292418820,0x2d2e6b04628d00,0x316e434441a4c0,0x246e62ca8389a0,0x28e5200461b820,0x40a410ed2b8c0,0x256c28da743840,0x358e321211ac80,0x1d401942923840,0x8ae48d4c01d60,0x280111c83338a0,0x242a8c2438e0,0x358b221211b8c0,0x31a81acc223920,0x2d23430462b9a0,0x2d8d124c543860,0x8a758d4c03920,0x21ae219604b020,0x10ce005a762140,0x144e51d6148c00,0x190e0918a5b400,0x31693346413900,0xd2e2898a6ace0,0x356c098644a900,0x486381a543940,0x1ca20a9241b800,0x28e0690462b020,0x2801114c3238e0,0x316a4186413400,0x2561115a740c00,0x28a73046413400,0x10c8501876b820,0x350b219c348580,0x1c0a488830b0a0,0x8e56240b52060,0x28e52046613800],[24631,24579,436,1024,1292,1184,808,932,1432,540,684,1552,148,304,8,1668,53,13,41,17,49,29,37,25,9,5,45,33,21,1],[0x46a4a20b90c5a80638c1f000193,0x42a5a2704603998a5a01f0002a5,0x4494230344e430cb51c1f000463,0x4004a74994b621ae10c1f000495,0x409523680e652dcc4081f0004aa,0x44b5c8614411814732c1f000c2c,0x41216d30d272a8016381f001151,0x46b98b52505104e30181f00128c,0x410ce55212b6998e0041f001b04,0x4735282b16a31c201881f002452,0x41890959caa0b0c07341f002942,0x4731463b569414620801f002a28,0x43a98070c222a1a95981f003310,0x419d41608a84adcd3001f003848]),
(0x4c4128e49e0043ac816431e,[0x15a758c2953840,0x28ed2046613800,0x147304a86b880,0x1cae504644b400,0x1d45708090b460,0x29ae00444194c0,0x212b534c03b080,0x1c62b48a41c20],[20535,20523,20511,20503,10,24591,2,13,5,24583,53,25,45,29,37,1544,1708,1460,540,21,816,424,1432,1428,17,1168,41,552,640,820,1060,160,148,932],[]),
(0x5050d0261e008c33618321e,[0x31472844d19000,0x29872844e19000,0x409398ae229a0,0x298071c8628820,0x4043952c73540,0x4ae5012769180],[20535,20531,2,5,53,49,29,45,9,25,13,41,896,424,37,1684,804,156,180,1692,280,272,1548,33,1460,808,1664,21,176],[]),
(0x543c0019998f0a0061b31e,[0xd666890c724e0,0x5446810c724a0,0x3560628e928900,0x35cc500613a4a0],[16439,20531,20515,948,160,2,10,24591,53,49,5,13,1436,29,21,1324,37,33,24615,180,41,24603,17,25,24599,436,432],[0x9721aa398a462c2018825402c20,0x97214d3998b2906208025402c80,0xe6b16a4a0e62906208027602e00]),
(0x543c0019998c383610331e,[0xd666890c724e0,0x148a6052d43800,0x584680ca71ca0,0x102b6144668120,0x35ca6016149ca0],[16439,20531,20507,1332,432,10,2,168,13,5,41,37,692,53,1432,560,21,1168,33,24607,17,688,29,180],[]),
(0x5c30c061e18c3831863fc0,[0xd8d4242b03840,0x5ac51c6613800,0x98d40c2b03920,0x86c5a42403500,0x5ac50066138e0,0x1ac51c6610480],[20535,20531,24623,944,18,28695,10,2,49,24591,53,29,21,800,1072,1324,1460,1704,45,13,5,1692,37,25,1560,1168,912,1700,676,668],[0xa5990e3a58d188a40801ca03083,0x97350a290e65b02018824803090,0xa7356c3992829020188234030b0,0xa32da9638e8188202901ca0320c,0x973548398a45b06208024803210,0xa7358b4a0e62906208023403230,0x84994d71d6c2906208025a03280,0x54998a22da7188207201fa03281,0x54994c69c8b189c80801fa03284,0xe6b16a4a0e62906208027803290]),
(0x35030c041c18333379e001e,[0x312d31c6112000,0x30ed4242301840,0x18ea4a00b0b1c0,0x40d31c8e2a980,0xc4d424ae22d80,0x39a53846a13000,0x39a548c2b03040,0x2a61ca8234c0,0x86b624862b500],[20535,20531,24623,948,18,684,10,2,49,176,5,13,29,33,41,432,53,1544,1312,1536,37,24611,45,25,1432,21,1204,812,1064,1424,1700,1692,1680,1296,400,144],[0x7339ac5a9282906208027a00d40,0xe6b16a4a0e62906208027c02290,0x57348c4a16a3982018821603083,0x5735845a928398620802160320c,0x67316d525070806229025603280]),
(0x3503c0041878cc8c6180cde,[0x304d31ca120c00,0xc4c214ce3ada0,0x407429ae624c0,0x10ab60d2643440,0x98530dab21dc0,0x18ec504481b800,0x39a9384aa23000],[20535,20531,20507,1204,408,10,18,2,25,164,5,21,49,1552,13,1536,53,688,672,45,37,176,29,180,1040,776,436,936,1308],[0x64a1aa3b96c0808518825401144,0x93290d214ee0816c18824c02484]),
(0x303f3c18060033331e7b300,[0x2c0a21447184c0,0x296e21446184e0,0x2c8a080e331440,0x148e52da139800,0x2d4e004e331040,0x2caa704e331000,0x161408ac22860],[20527,42,24607,26,24599,18,34,2,10,424,45,13,28727,29,37,5,1416,1432,1712,21,53,24591,49,1588,936],[0x85a9cc4b46231c2021427600511,0x84b062291ae0814b39821a00c44,0xa5b062291ae0812839821400c4c,0xa62c6229128399ae08021400cc4,0xb531286b820188a439824a00d0c,0xe6b0a45a928188e608027e00d44,0xb629286b8a43982018824a00dc0]),
(0x45030c061e18c3831863fc0,[0x86d424040b160,0x40c51c6e134c0,0xc4c5a40e0b500,0x2d31c441b140,0x356a188a122400,0x3527188a122c00,0x28ed7142b01880,0x3547590090b8a0,0x354e2140909d60],[16439,24627,692,18,24623,10,436,800,2,24611,21,5,13,41,29,1572,49,1564,33,25,664,53,944,676,45,1324,1448,668],[0xe6b16a4a0e61882029028002281,0xe6b14b39928188a408028002284,0x94194d3b98b2906208025a022b0,0x9721aa290e6188205b025002c01,0xa3390b6b127188a408020c02c03,0x97214d398a41896c08025002c04,0xa3396849dac1882029020c02c0c,0x34092c6b94b2902039821a02c30,0xa7356c3992829020188234030b0,0xa7358b4a0e62906208023403230]),
(0x454303078606f0a0061b31e,[0x409231ae59500,0xc4b3a90e499a0,0x356950c2703840,0x212b6046413800,0x2da20a46853800,0x256d4006c13820,0x3085400c93b820,0x2d2d3080a2a060,0x28e6688ab23860,0x2d286882a03860,0x40c5a4ae23500,0x19ca61067120a0,0x2d2d7082a02060,0x39ab0814819520,0x15cc51c24034c0,0x25687046c13400],[20535,20515,948,692,416,10,2,33,148,13,5,21,53,29,49,776,25,41,1324,17,552,1408,1564,1200,45,1572,37,1296,180,1448],[0x4688ee330ab50c2042423e00d01,0xd4a90c5b8853982018828000d10,0x4638c23b46a5950908023e03204,0xd7316a424c72906208028003280]),
(0x443330007e600f03679b300,[0x10ad4242603160,0x1cca4ac6e121a0,0x21cc5a46511c80,0x396851ca3234c0,0x392d614e132080],[20535,20515,180,2,1440,10,26,18,928,53,29,21,5,640,33,13,49,41,948,672,45,37,1200,1448,1324,1572,1032,1664,1688,1040,136],[0x9715846ad06080433a827400245,0x9591a563820418ea10c27400815,0x96b14b398622150e08028000914,0x64a9075b020189ae29025201304,0xd72c2c028e6188a44a024401e00,0x932cec534851882043828002241,0x9721aa398a4080625b025202c01]),
(0x4333c00079e03333061b300,[0x1ccc4a0a322c40,0x250b1994e688e0,0x250a38d6e69840,0x18ee424a322c40],[20511,26,20495,10,24631,2,180,29,34,18,13,5,692,21,37,53,1204,45,41,24627,912,384,49,408,136,664],[0xb531cd4a0202906239818a010cc]),
(0x4543800199980f0f671b300,[0x2c514481b480,0x86d31c090b160,0x86c59c28034c0,0x2d214491b140,0x18ec4a0441adc0,0x39ab2a86838520,0x148a7050d4b000,0x2c6b8a322840,0x3984080ca40ca0,0xc4c59c2e034c0,0x388a3202b03120,0x38cb2206a13120,0x40d2144a1b1c0,0x1ccb10d0d4b1c0,0x39445a42603500,0x39665246413500,0x1ccb70d0d4b040,0x15447012c43420,0x1d667092c43460],[20535,20531,1204,1072,10,24591,2,37,136,53,33,49,21,29,13,5,25,45,17,41,948,944,1324,1692,536,1556,1448,784,1564,1684],[0xe6b16a4a0e62906208028200445,0xb6a4ca1890429d8e08027400454,0xe6b14b4a0a43982018828200815,0xb6a546188a74102063827400851,0xb4b48710d062a98e08027400c14,0xb4b4e410caa4182063827400c41,0x52390652d2d3b06208027e01150,0xd639272150b32862080278011a0,0xd7316a2910931c62080278022a0,0x5711ac5a9283986208027e02e00,0xa7356c290e64a02018823403320,0xa7358b291283986208023403380]),
(0x403f0c061e18c3b319e0000,[0x10a30b9624a800,0x3560628e928900],[16407,18,20495,10,20487,2,24631,21,24627,13,5,53,24623,944,29,45,1324,33,25,24615,49,41,28707,1448],[]),
(0x128114207e0033cc271b300,[0xd8a48826034e0,0x86d080cc4a9c0],[16439,16435,20495,10,20487,2,24623,13,5,940,49,45,564,53,784,29,21,688,33,24619,37,25,41],[]),
(0x429114207e003cc33160cc0,[0x4e95018d708c0,0x14d38469708c0,0x86a604872b800,0x2d1312331d40,0x4076a98e10cc0,0x1dcc5016129840,0x35c33050a22400,0xc4a700ad23020],[20535,20531,1332,1456,2,20487,5,384,49,45,940,9,284,29,21,272,41,680,24615,33,288,1060,13,520,436,176,1548,25,536],[]),
(0x628114207e0033cc271b300,[0x5ac200451a900,0xc4c5012e3b420,0x9aa48c27038c0,0xc413358e02540,0x282e68c8628040,0x1ae1048c42860],[20535,20531,10,2,13,5,49,29,53,33,25,17,41,680,1700,384,176,1184,37,21,1204,1060],[0x5711ac5a9283986208028402450]),
(0x5c00fc79e78c3831860000,[0xc4d291614a000,0x404188ee334a0,0xc4d2812e59020,0x27711a550cc0,0xd256890122c00],[20535,20503,18,53,21,10,2,13,5,25,136,33,29,45,912,436,41,37,1324,1448,668,1672,1664],[0x5225ca42d8d1882039825800170,0xe6b16a4a0e629062080286002b0]),
(0x51515207e003c827940cc0,[0xc402a14c091c0,0x4071298e48cc0,0x4ea63403325c0,0x234b14811dc0,0x212b534c03b080,0x18074394b08920,0x4ec5392369800,0x94371028018a0,0x1d2d3058a581c0,0x4e95198e68800,0x86e0290621420],[20535,20531,20523,1072,180,936,41,25,33,416,5,49,53,32,13,1,564,17,37,784,9,45,21,688,136,1556,24623,29,1700,388,12,24615,1060,432,812,1308,384],[0xe6b16a4a0e629062080288004a1,0xd13161238aa1a50031c23002206]),
(0x95115207e0028c37940cc0,[0x4ec50123719a0,0x5433804c719a0,0x4ea481a2730c0,0x2862384a623400,0x9c33048a42400,0x38626010923420],[20535,20531,20523,1200,680,2,164,5,37,292,53,1460,41,384,25,812,288,1032,29,24607,49,33,276,1308,400,21,1184],[])]

set_option maxRecDepth 9999 in
private def da_14_13 : Ds := [
(0xc1515207e0038c27940cc0,[0x4ea481a2730c0,0x495050770cc0,0x4e95198273400,0x28cd49d000b080,0x9402b8c809060,0x234b04851dc0,0x18e95056273400,0x4c069d2c129c0,0x4c77014c68920],[20535,20531,20523,20507,688,24,49,13,5,1024,53,25,936,180,1,41,276,29,9,37,1160,45,40,436,1308,784,812,552,1300,388,1712,292,32,1676],[0xe6b161208aa1a50039823000581]),
(0xd1115207e0038837940cc0,[0x547101a970cc0,0x54238069734c0,0x346a600872b820,0x346a604a723800,0x4ea600c3725a0,0x38434850c29800,0x212b534c03b080],[20535,20531,20523,1072,180,2,5,936,416,53,41,49,24623,25,17,812,9,13,256,648,21,564,1308,1160,29,292,1036,1568,1048,276,520],[]),
(0x40cf03078606f0ac0678300,[0xc454814e3ac20,0x4055898e22460,0xd656882702540,0x2c6e485a850800,0x2558d8a22440,0x15ca61046184e0,0x11857182a020e0,0x8654854c3ac00],[20503,20495,10,20487,2,24631,13,5,512,21,1076,49,904,17,136,1440,1564,33,29,404,53,41,552,1572,1324,144,37,25,412],[]),
(0x126115207e003cc34940cc0,[0x4c76814c70920,0x4c2381a372540,0x4e3301c262540,0x5466004968ce0,0x2862384a623800,0x9cd5050628c00,0x35c92a00b08980],[20535,20531,20511,692,2,20487,5,1428,17,384,13,9,280,812,53,45,25,1036,540,41,29,21,680,1060,1672,24619,37,1688],[]),
(0x128115207e003cc33940cc0,[0x29a61856223000,0x35c61856223000,0xca684e372440,0xc4d7008c42820,0x39833850a2a400],[16439,20531,20507,688,180,2,5,1428,53,256,13,49,25,432,17,45,24619,33,9,37,21,668,1588],[]),
(0x128515207e003cc339408c0,[0x40c10ced4a9c0,0x864029ae404a0,0x182a6b8043a440,0x2e1292561860,0x312742c25035c0,0x1471058e28cc0,0x350b1118648dc0,0x5233298269c00,0xca0429c161040,0xca87080d62880,0x1433844c299c0],[20535,20531,20507,688,180,1428,25,21,260,9,1,8,49,13,53,5,384,45,17,33,536,41,37,24619,29,1060,24615,1672,1536,288,648,936,784,768,308,36,1548],[0xd7316a4a0e62906208028800145,0xd6396a4248531c2018828800225]),
(0x12a115207e003cc32940cc0,[0x4ec3006d72920,0xc2385a372540,0x4c71012373540,0x4c76814c70920,0x212b534c03b080,0x35c24850623000,0x386a414020b080],[20535,20531,20511,564,176,2,5,1424,256,21,49,29,1032,45,13,9,33,668,41,432,776,1548,37,25,1304,1184,1436,1556,1680],[]),
(0x12c115207e003cc31940cc0,[0x4cd3804c72920,0x5ac3006770920,0x5aa48067130c0,0x4c76814c70920,0x312d7056341c00,0x386a4142203080],[20535,20531,20511,436,2,20487,5,308,13,1032,53,9,33,776,688,49,536,25,1548,37,45,21,24619,17],[]),
(0x134115207e003cc35940cc0,[0x350c10d6149400,0x4091b4ce38980,0x9437008d29820,0xc4a4142e03480,0x312d7056341c00,0x3462600a943820,0xc4a6848c2b800,0x2c10ced4a9c0,0x35892a02e00d60,0x39433808c29820,0x25cd3856c41800,0x86e0050623540],[20535,20531,20495,20491,944,2,20487,5,49,9,1032,45,21,53,17,29,33,1536,1060,13,37,680,1548,280,308,1556,176,1708,1564,1672,384],[]),
(0x2d0115207e003c837940cc0,[0x5433804c719a0,0x4ec50123719a0,0x14d49c4c19820,0x4ea600c3725a0,0xc4e6848c42800,0xc4e680ac42820,0xed3058272540],[20535,20531,20523,1072,948,2,20487,5,25,288,776,41,33,49,688,53,28711,29,936,1036,1308,1032,37],[]),
(0x628115207e003cc33940cc0,[0x9430b48e29800,0x34261892470140,0x860229c6095a0,0x2843304a0239a0,0x1163300254a1a0,0x883328a0439a0],[20535,20523,20507,20495,1432,2,140,5,13,256,41,53,136,916,668,1700,556,648,24615,432,1076,17,37,25,9,1308],[]),
(0x85513219e000af01e1b200,[0x10aa600ee32420,0x2886088a3381c0,0x18ea4b9a22ac80,0x25c03b04542c80,0x14ea610c16a400,0x1cad4b14b311c0,0x15413b48c019c0,0x28a4704e233400,0x2885104c33b800],[20535,20531,20523,1456,40,640,41,1,300,21,37,520,49,53,5,144,17,676,664,776,25,644,29,1184,45,24611,9,560,936,1308,1704,1684],[]),
(0x40cf30007e600fc31863300,[0x14860052e5b0e0,0x15276116132000,0x148c3852e41800,0x1ccb095a04b880],[20511,26,20503,18,20487,2,10,29,28687,21,5,1176,896,152,41,948,53,45,33,13,1688,37,49,24631,144],[]),
(0x13411c207e0033cc461b300,[0x40d188ae42980,0x35881052558c00,0x35890890e58060,0x31a81812e58820,0x31a900d0758440,0xc4a680ee33020,0xc4e6b0e132400,0xc476b14e30520,0x31a950d0758440],[20535,20531,20495,10,20487,2,13,5,24623,45,53,684,37,29,21,33,49,1672,1536,1184,1456,25,776],[]),
(0x4c4110e1e60023cc678001e,[0x284d214e130c00,0x29a610c0e094e0,0x8ed60cc5525c0,0x154e0806813480,0x34ca704e512c00,0x8e548da451980],[20535,20523,20507,20503,1176,10,2,13,20495,5,25,17,37,24583,45,49,29,436,512,144,552,21,408,404,688,400,41,1684],[]),
(0x7303cc67fe00f030003300,[0x1cc14904e1a0a0,0x1cc4189212a000,0x14860052e434e0,0x1ca67052241000,0x10a931dae58100],[20515,20511,26,20503,18,10,24591,21,2,33,53,45,932,13,29,5,37,640,1032,1176,1448,672,136],[]),
(0x5032c02600603c2b79580c6,[0x4033a96e2a580,0x25a77010a32c20,0x254b58e19d60,0xd857004b22820,0xcac7048a12c00,0xcab6048a13800,0x28e9600c343820,0x40d51cae5b120,0x2ca36808913820,0x212b534c03b080,0x1d2d504cc43800,0x24ea684cb43800],[20535,20531,20527,944,300,2,180,5,49,41,53,25,1032,9,45,33,816,17,29,1280,24595,37,13,692,1292,1684,1444,424,1688,1564,1552,1536,21,24615,1664],[]),
(0x19815681d81300c1e42680,[0x1506504e2231c0,0x8cb0b88328120,0x1106538e22b400,0x28016a04c191c0,0x212b534c03b080,0x2ce9299a2611c0,0x31c71a4ab405a0,0x2802410650b5c0,0x35c71a50c20160,0x39233ac0c099a0,0x38a46284d58500,0x35c33ac0951180,0x398158d422b520,0x2dc2390664b4a0],[20535,20531,20527,20523,812,1176,45,25,680,37,5,276,1,33,53,1076,32,9,41,21,49,29,17,13,152,556,292,1680,1420,1664,1072,1180,1540],[]),
(0x60c15681d81300c1853e80,[0x2da61a4ae23040,0x10cb41c4e680a0,0x212b534c03b080,0x344b710654a8c0,0x923701aa59820,0x24615b047035c0,0xc4d0a92c581c0,0x188b01ca96a1c0,0x196d394484b880,0x2d23335843b840],[20535,20531,20527,20523,940,296,45,29,37,776,1,25,1176,49,41,552,9,17,16,33,5,53,13,21,24611,428,300,1420,1152,564,1688,1300,1680,1328,556,1568,1564],[0x6731646a861100e92a022202340]),
(0x4a80542985810c03271b31e,[0x40a4b1ae22ca0,0x35ca308080ac60,0x29cd2846413000,0xc4d3ad4e430c0,0x31aa4846542c00,0x2dcd38c060b040,0x29cc2146012020,0x398a388282ac60,0x35ca3202201060,0x2dcc308274b460,0x29cc2046513400,0x1dcc308ab4a060,0x2dcc31c030a440,0x1dcc30ca24a160,0x11cd284c042540,0xc4b434e6629c0,0x25cb284cc39000,0x39ab2046932800,0x2c89500cc3b420],[20535,20531,20527,20523,10,24591,2,13,5,24583,53,45,49,41,37,25,17,24615,33,21,29,804,536,432,180,172,1576,1044,1288,24599],[0x67002852ced2912c10c28800065]),
(0xb405c2985810c03461b31e,[0x86b534c03a180,0x4096b08e2a960,0xc48634ee32d40,0x2d8d3882603860,0x29ac2806413820,0x1cc85888c4b860,0x4095158e5b480,0x2dcc31c2202460,0x29a04398408ca0,0xc4859dae530c0],[20535,20531,20527,20523,812,10,2,664,41,5,13,24591,17,25,45,33,944,37,21,49,172,29,424,540,53,1076,692,1200,1576,1684,1572,1696,1296,24615],[0xa6b1cb215271882032027401481,0xd7316a41c892982018826e01490,0xa6356e2906249cc808027402824,0xa5b9ac290e94182018826e02860]),
(0x4982602304278013389f01e,[0x86c5914033520,0x248c70c060ac40,0x28c8708ad3b060,0x86b5212e219a0,0x2da47050911c00,0x248e004451ad80,0x356440c2a03840,0x2c8d00467125c0,0x19c860caa3a440,0x214668cab3b840],[20535,20531,20527,1328,1196,10,2,13,20495,5,49,45,24583,41,21,29,33,25,53,1044,420,1664,428,180,796,436,672,37,17,1704,1444,1544],[]),
(0x3300ae4c4c1188740191c0,[0x409508ae68ce0,0x256228580335c0,0x2562700c761420,0x221b92759540,0x8e97182b00d80,0x402729275b460,0x1c49500ce60c20,0x212b534c03b080,0x156d338040a500,0x29734e512960,0x256263827034c0],[20535,20531,20527,20523,812,2,180,25,5,29,384,13,21,17,49,1204,37,1064,896,33,45,9,41,676,296,532,1408,172,1564,156,1036,796],[]),
(0x2c42b24c4c118878038998,[0x82b381a572920,0x40c1254d71d60,0x2565088c773400,0x8275a54573400,0x256c100c769420,0x2d8d0250233820,0x92171d6a69400,0x2d8d024c243820],[20535,20531,20527,20523,684,1172,45,21,1064,41,9,276,53,49,1,20,37,436,908,1176,29,1440,1328,672,1676,1672],[0x70050a199626148e4b4230002c2,0x929060718286b16251c27200922]),
(0xac02b24c4c108878038dd8,[0x44b5012c71da0,0x44d4814c71d60,0x358b504c243800,0x190c291a958dc0,0x1163300254a1a0,0x394c1902601d00,0x31ca5808d42420],[20535,20531,20527,20523,684,2,24583,45,21,9,276,37,560,25,29,49,13,5,1168,53,17,436,41,1064,33,804,1288,1576,1572,540,1672,1160],[]),
(0x608454a66608c008380c9c,[0x212b534c03b080,0x1243396268500,0x316551d23685c0,0x38c34b54510180],[16439,20531,20527,20523,20519,936,820,37,25,49,13,284,21,53,540,41,408,9,1,20515,17,45,33,1028],[0x17290468d2c31c022ac23202c01,0x172dac42464398402a823203240]),
(0x300c454a66608c808780c9c,[0x350510d2771880,0x3503214c772440,0x15a74118272460,0x15ac2246b3a1c0,0x15a438d2e43040,0x346629d0911180,0x9041b407718a0,0xda63b90a11180],[20535,20531,20519,20515,20507,20503,53,49,37,25,1428,17,416,13,33,556,9,21,296,24619,29,276,24607,1028,512,32,400,820,804],[0xe0a90468d2c31c022ac23202182]),
(0x3204454a66608c808580c9c,[0x350628923091c0,0x1902081aa1a5c0,0x2501239ab31400,0x15a46384b40d20,0x19a30b10a125c0,0x212b534c03b080,0x11057092768060],[20535,20531,20519,20515,944,180,33,1,804,37,25,9,49,32,29,41,17,432,53,13,296,21,24619,1028,5,1172,524,684,1564,1168,776,24623,780,556,424],[0x90a90468dcc31c022ac232002c1,0x91ad04685cc398402a8232012c0])]

set_option maxRecDepth 9999 in
private def da_14_14 : Ds := [
(0x4b00454a66600c800780c9c,[0x10a76892e5a060,0x883020a63b5c0,0xc4531dac429c0,0x1040b84b69920,0x34825b86a41400,0x14834b9ac12ce0,0x1a40ac49429c0,0x212b534c03b080,0x868538a069cc0,0x266a92242dc0],[20535,20527,20523,20519,436,44,37,25,33,296,13,776,9,1,41,556,45,29,17,53,21,24627,688,49,1044,524,160,912,1668,1280,20511,1436,276,1424,1168,1288,904],[0x30563711aa49d0513022200095,0x30adac425c4398402a8232002c1,0x34ad04685cc398402a823200c81,0x862dae08920394c41a822003102]),
(0x15c4ce61c610fc01843200,[0x4823810a714c0,0x4c5100e872880,0x102285461b880,0x4023910e514c0,0x4027288331d00,0x4062914712120,0x1022846653880,0x8261a80c221c0],[20523,20515,20511,1564,816,2,20487,5,1696,25,280,520,17,33,640,45,21,1424,37,9,49,28711,41],[]),
(0x1703c0026018b02319832c6,[0x186684e971460,0x4a71816653580],[16391,2,20535,20531,20527,816,5,1304,45,1192,53,37,944,49,24611,29,25,24599,41,13,416,21,33],[]),
(0x128114b878013035800f0c,[0x31c72b5684a880,0x212b534c03b080,0x1509719a361040],[16439,16435,20527,20523,20519,552,49,428,37,45,29,948,53,680,17,20515,33,20507,41,20491,21,24583,24579,13],[]),
(0x7008114b878013035840f1c,[0x34c92a0e371040,0x15033358971040,0x34c24240371ca0,0x212b534c03b080,0x2127299c4609a0,0x15061a5cd23040,0x3506188e9238a0],[20535,20531,52,1200,1072,1280,49,37,948,25,21,680,29,9,1436,53,788,33,1676,17,552,772,300,560,1176,544,1032],[0x51110671d215006d62c27200146]),
(0x5cb0f818980cb01983e00,[0x2927081ae2a080,0x2547405a62b800,0x212b534c03b080,0x4062250e128e0,0x406720e24a860,0x40919888389c0,0x524400e2519c0,0x38443056760c00,0x2548381a671420,0x29282b82c01da0],[20535,20523,20519,20515,2,20487,53,5,512,820,17,45,29,25,1424,896,49,1576,21,37,33,940,41,1676,1700,1568,548,1692,1688],[]),
(0xac05c61e064cb01981200,[0x9c300568510c0,0x19c30058851c40,0x15c70054960c80,0x21c3005865a440,0x29865b8e269460,0x388708149688a0,0x25c4081a75a0a0,0x1dc9005a4618a0,0x354c238c938960,0x212b534c03b080,0x38a322c020a540,0x39282b00309d60,0x31685392669460,0x38443342702140,0x3909101a459820,0x38c74058968c00],[20535,20531,20527,20523,2,20487,53,49,1152,5,45,896,41,640,512,37,29,21,17,424,33,25,13,1076,9,816,300],[0x27358b525073148308028a03c00]),
(0x3014514b878013025840f1c,[0x15a33218271120,0x1da14198072480,0x190069041714e0,0x11a809ca0730c0,0x20cd124e3238a0,0x1163300254a1a0,0x18ed7202520120,0x11a1419c0614e0],[20535,20531,20519,20515,32,436,49,21,688,37,53,896,33,17,772,532,1436,29,776,25,180,24587,1668,1024,13,5,1036],[0x539106709215006d62c27202046,0x539106485c20298b1b427202109]),
(0x45c70f81898b0201983218,[0x5043804571940,0x547480a623900,0x507501c532480,0x408290c713940,0x40541d2a11880,0x1071194e22420,0x10a3852571880],[20523,20519,20515,20511,1572,2,20487,5,37,796,9,49,25,272,416,688,45,17,13,148,33,300,1432,41,1704,29,1700,1152,1036,768],[]),
(0x453c002601eb0231f9b200,[0x5846804b70ca0,0x212b534c03b080,0x25cb1850d50800,0x38ab034e953020,0x396542824024e0],[16439,20531,20527,816,172,2,5,512,45,1204,25,37,41,944,53,49,24619,29,24611,13,33,21,520,17],[]),
(0x1943c002181ea03c1f60cc0,[0x9ac58c24038a0,0xd8d2142b03840,0x40960d0e33440,0xc4d22c0e624a0,0x8650816d22580,0x8692902b031c0,0x35cc004e22a060],[20535,20531,20527,816,428,10,2,45,13,536,17,37,1168,24583,53,21,948,49,1440,680,1316,1416,41,1192,5],[0x331dcb1218953420290286030a0]),
(0x70c3cd661f8333c000001e,[0xc49299ae610e0,0x40b3950e51880,0x1163300254a1a0],[20511,26,20503,18,24631,2,24583,10,29,1048,33,53,1176,1424,5,684,24591,13,1184,37,21,45,49,41,692,664,1680],[0xe5a9286b0a43986208027a003c0,0x920cea2896e6350608027000454,0x9128a33918d5b82041827001051,0xe6a9885a4e62906208027a02830]),
(0x4153c002601eb0331f1b200,[0x2d4d2150149c00,0x4035b58e11520,0x2cad7014939020,0xd227010c33420,0x2da5705443a400,0xc49700cd43020,0x35654282e024e0,0x2ca93a808091a0,0x3849200cb43020,0x10ac51c2602dc0,0x25cb1850d50800],[20535,20527,20519,20499,436,2,20487,5,53,37,17,1296,25,41,29,33,9,1152,13,1176,45,1196,1444,1032,172,164,1424,944,948,288,144,1676],[]),
(0x4303c00218668c3c67e001e,[0x15a20916c1a400,0x25c82016d51420],[16439,20527,20519,20503,18,24627,21,1332,45,2,37,176,41,10,33,1076,25,29,436,13,5,49,28699,180,688],[0xc3396969d480806229025602a30]),
(0x4343c0038078830f5878cc0,[0x352b1890151400,0xc414b58e01560,0x2da90894e40060,0x356a1052e40c00,0xda12896c025c0,0x10ac418471a5c0,0x1cb104ed53060,0x35627242502860],[20535,20527,20519,20495,10,2,24583,37,13,45,33,21,29,5,41,17,53,1196,1444,1160,49,428,420,1416,688,1684,400],[]),
(0x424650b878013025060e16,[0x3560628e928900,0x352b2b8ea11980,0x11c8080a7128c0,0x1dc80812412cc0,0x92b2b8ea6a060,0x38cc4242301ca0,0x3904194ca02440,0x244b2b8ec6a060,0x39430804c29160,0x31c30812a29960,0x39630812c11d40],[16439,20531,20527,20523,20519,552,41,17,16,21,692,9,53,896,37,29,284,45,24611,49,25,5,1588],[0x158c44429cd3b12628022c02224]),
(0x1054650b878013035060e1c,[0x24686344672ca0,0x352c4196e19ca0,0x352b31c61621c0,0x146c42546709a0,0x24a873467130c0,0x20ad23927188c0,0x250d1386b314e0,0x24626aca7431c0,0x212b534c03b080],[20535,20531,20527,20519,20511,688,49,21,1300,9,29,45,37,788,25,1,300,17,41,53,180,33,13,424,24,1536,48,24611,1460,544,656,1416,948,1576,932,1684,1292,1160,1668],[0xe6b16a4a0e62906208028c01241,0x34840a62d0e690e53082880210a]),
(0x10d0650b878013035060e1e,[0x356c385261b800,0x358b304674b800,0x18ed7010c49020,0x2dac7052a19c00,0x212b534c03b080,0x3944188080aca0,0x39441942803040,0x316d700664a820,0x38c44a0e2034a0,0x25033b4ab119c0,0x31a11acca025c0],[20535,20531,20527,20519,2,24583,37,25,49,20511,21,688,29,9,45,5,788,33,53,13,300,17,1076,24619,1196,41,436,1180,24595,1176,1676,180,1200,424,1436,1040],[0xa435cb398012898448c23002019,0xb4384a3992d0b08019428c02109,0xa404023b1cd2acc448c23002501]),
(0x10a9054b87801303586060c,[0x25872a16e68cc0,0x18e80118e485a0,0x1ccc005ab491c0,0x34e04acc2231c0,0x20c4494e26b1c0,0x212b534c03b080,0x190e69ca062480,0x212d2898438dc0],[20535,20531,20527,20519,20515,172,45,5,288,21,17,9,33,388,53,49,772,37,29,25,1,520,13,41,664,932,28715,1036,1180,768,804,928,1176,1556,1680,24579,1460,1052],[0xd3a023498a47300b50822000149]),
(0x209cb83c00580c532664318,[0x566600aa70880,0x4ca5812c71480,0x8b48585728c0,0x292e204ec41800,0x114c301ab42420,0x40b510ae11980,0x254e305a541000],[20531,20523,20519,676,1712,2,148,5,49,21,256,37,29,1072,820,25,1432,936,45,1312,164,168,41,17,556,1064,1308],[]),
(0x6a010c0b878013035860f1e,[0x19076912161400,0xc496956e62900,0x18e44a025031c0,0x398b31c6112000,0x20c9694e361040,0x11a6704a742800,0x35ca4140221860,0x9c968d68628a0],[20535,20531,20515,20507,10,24591,2,33,25,152,13,5,53,49,1052,1040,37,21,1664,41,17,1072,1696,1076,1688,436,180,432,176,1568,788,1324,1448,1672,820,816,1560],[0x4731a54a0e65a86208027c03140]),
(0x1141c016611830c36100cde,[0x1d866806913820,0x3560628e928900,0x1d2d3046c13800,0xda5708e462500],[16439,16435,20519,1456,420,10,776,13,2,5,24583,49,45,21,24619,53,24611,37,33,24607,680,41],[]),
(0x2330f3181e7800006180cde,[0x246831c81289c0,0x2448398a120c00],[16423,34,20511,26,24631,1432,160,2,37,29,18,21,24599,5,45,1552,53,49,10,24591,41,13],[]),
(0x2501c01581e0038c061b31e,[0x102b6144668120,0x31cd2146011c20,0x1d2d30cac23840],[16439,16435,20519,1456,692,18,10,21,428,53,13,2,24583,5,49,37,25,29],[]),
(0x2c0071c63bf0f8000001df8,[0x1ccd1008e1a020,0x25073088128c00,0x26489ae3a900],[16439,16419,1588,288,6,2,20511,26,53,49,1200,21,18,9,14,692,41,1664,29,33],[]),
(0x2b0071c83bf138000001df8,[0x18e859023038a0,0x828481c76a8c0,0x212b534c03b080,0x4131d496a1c0],[16415,26,20535,1432,308,6,2,29,28723,45,1024,21,9,18,14,24599,37,28715,49,24615],[]),
(0x1fc1fdc7f1e7070e000000,[0x2507189a163800,0xc20309253b880,0x212b534c03b080],[20495,10,6,2,24615,34,30,50,32823,42,13,768,22,18,37,25,32815,53,24603],[]),
(0x2540953061878023610321e,[0x566280e973080,0x2b694cc224e0,0xad5852771180,0x56d200e9618a0,0x40c22cee698a0,0x253b08d4adc0,0x4ab680c722580,0x38c74882d01060,0x1dc66044b1b400,0x25311ab625c0],[20535,20531,20519,1072,180,2,5,37,25,804,17,1328,33,53,9,896,29,552,49,45,13,308,24623,1164,1672,21,1692,1296,780],[]),
(0x19415431801f038c671b300,[0x2c5b4a372040,0x2c2d1890770180,0x86c0ad203b9a0,0x8670accc481a0,0x3420188ac43960,0x30626ad213b800],[20535,20531,20527,20495,10,2,20487,13,5,24615,1076,800,33,812,420,53,688,384,408,29,21,776,49],[]),
(0x630c0f2065e00fcf0000cc0,[0x1dcb080ac488c0,0x102b6144668120],[16415,26,20527,20503,18,20495,10,29,2,24583,21,13,49,28727,37,33,24627,5,41,28715,53,45,24615,172,1408],[])]

set_option maxRecDepth 9999 in
private def da_14_15 : Ds := [
(0x5420f18199ecc8c6100cc0,[0xc4609d6e23400,0x4c01898d438e0,0x40d30d22638e0,0xed4044919980,0x1c226b80b33060],[16439,20507,1332,1204,1432,164,2,5,10,13,384,45,1024,24627,37,53,24607,17,33,29,49],[]),
(0x1c1ef001f9f038380e38000,[0x4402152353980,0x25073088128c00,0x1464608e133800],[20503,18,14,20491,6,2,34,26,24615,9,24607,29,21,640,932,912,37,53,45],[]),
(0x84f441064c18027b03e118,[0x4e0609495b8a0,0x1cab101aa73020,0x4a25818a4b8e0,0x4074b1425b8a0,0x4074956253980,0x29677050269000,0x102b6144668120,0x304e394614b400,0x4097094c59ca0],[20535,20531,20527,432,684,2,172,5,49,53,45,512,13,41,944,9,308,29,21,1292,176,788,296,1708,24615,37,928,1536],[]),
(0x58402a30c0c18027a03c1f8,[0x44702d4d730a0,0x967604aa6b800,0x34ae5886131c00,0x3560628e928900,0x4406ad454b8e0,0x825381cd4a960,0x80b4b0e12a9c0],[20535,20531,436,1456,1292,6,2,304,9,13,812,936,53,41,33,29,1176,1664,1052,788,45,49,308,1152],[0x83a9253386d2316208028a008b0]),
(0xac7833010f180730c41e0,[0x293898572cc0,0x82702565730c0,0x24c53894173400,0x2712566730a0,0x926005ae3b0a0,0x92c381ab71820,0x212b534c03b080],[20535,20531,20527,20519,1068,2,176,5,384,21,768,53,652,37,29,940,1300,25,32787,9,152,276],[]),
(0x692890a84e18003901a31e,[0x567680ac72540,0x5a45818572920,0x56d2814471d20,0x4ec5808d71540,0x212b534c03b080,0x48d381ca49580],[20535,20531,20527,816,940,2,20487,5,284,37,1160,17,564,21,33,29,25,1040,672,49,53,1288,1708],[]),
(0x154f0281d800f0c6103e80,[0x41530ce39060,0xc4031d8e52c20,0x46510283b1c0,0x86c32c2451dc0,0xc2c3880b519c0,0x212b534c03b080,0x2a3206461dc0,0xc276384b329a0],[20535,20531,20527,20523,940,560,41,33,29,180,1,17,1028,25,45,53,5,428,9,49,48,28711,13,296,152,176,284,408,772,28695,552,424,1292],[0xe6a5681a982080e62902200006a,0x16a5681a982700e6290220000a5,0xe5b1a2081281a8e53102200060c,0x15b1a2701281a8e531022001203]),
(0x429014c8787fc3303160000,[0x8682812761020,0x5033004471da0,0x464400a6709a0,0x14437018449c20,0x468289a771000,0x4820ced71420,0x853386713420],[20535,20515,20511,1204,156,2,5,53,29,37,21,17,33,49,9,13,1568,148,416,1424,1676],[]),
(0x8a70a10a487800fe061ac0,[0x589388c373400,0x4ec181c96ac40,0x8e36054973400,0x123604a771840,0x3560628e928900,0x261ad2561dc0,0x2938cc272d80,0x2ce342825035c0,0x674896c2b820],[20535,20531,20527,20511,20507,5,24591,53,45,25,1072,49,268,1,9,8,17,21,29,1288,33,13,37,152,24615,1708,1568,1564,944,24599,928,20,44,936,1572,28,908,1668,256],[0xd601cb5250131c85188288010a1]),
(0x8b30a10a487800fe060ec0,[0x4eb60066709a0,0x587481a371840,0x34cc5808743820,0x1873044b1a5a0,0x4074896e68d80,0x1873044b725a0,0x19ac7010922c20,0x39232142a01840,0x402330e91b5c0],[20535,20531,20527,304,812,2,20487,5,45,9,1288,41,53,648,49,944,29,33,1052,1176,13,1332,24591,548,284],[]),
(0x16407410ac87800f4063e80,[0x5a34816271980,0x29188cc71da0,0x4024b4ec71860,0x31a908ca272c00,0x2910cce69d80,0x212b534c03b080],[20535,20531,20527,20519,940,692,37,29,412,9,45,5,25,796,49,1292,296,53,1,48,13,308,32803,420,156,1536,1708,1432,1672,512,1572,1164],[0xe31dab4958a410620802320030a,0xd325453918e42c2300823201103,0xe19da81154c590c908023202106]),
(0xd0d152864063c307f40000,[0x4835804c718a0,0x212b534c03b080,0x3805305841a160],[16391,2,20531,20527,20515,1708,5,768,33,948,9,384,49,21,45,24619,25,28711,17,20503,41,20499,37],[]),
(0x213240f0007eb03c1f98000,[0x8612152b73000,0x148b080e373440,0x25189ab72480,0x10a3081cb63440,0x212b534c03b080],[20535,20531,20527,1204,940,18,668,37,10,2,53,49,21,20495,1544,13,20487,32811,912,24611],[0xa7352b6110531c2300823200415]),
(0xdc113281c600f0c7e18000,[0x212b534c03b080,0x15c66206458520],[16407,18,20531,20527,20515,1708,21,784,33,10,428,13,25,49,176,5,2,45,37,29,24619,28711],[]),
(0x213113281c600f3c7f98000,[0x14836856e13000,0x148d189814ac00,0x35890910e380a0,0x40d2154e40d80,0x10ab6b06710120,0x39651892061880],[20535,20531,20503,18,20487,2,10,53,24591,21,5,33,49,1536,37,1580,45,29,13,676,41,692,176],[]),
(0x23401f08799f3cc04000cc0,[0xc4131d0e69000,0x4026a0ee33060,0xc4d3990129000,0xc2d3080541dc0,0xc406a0ce39420,0xc412190e694e0],[20535,20515,20511,692,1564,10,2,20495,5,33,152,29,788,13,49,1176,1672,53,412,160,1024,1700,37,21,17,25,932,1040],[]),
(0x62211412a519034c8703ec0,[0x40d5a04e33140,0xc4c7052b39800,0x30670ac48481c0,0x3546290090a1c0,0x3062585283b800,0x212b534c03b080,0x216a39424031c0,0x384d1812623020],[20535,20531,20515,20491,2,20487,5,53,9,24623,49,33,1204,37,21,520,17,29,45,688,25,24603,41,1700,1052,1684,1696,1040,904,1076,24619,304,1664,692,308,1672,180,1572,1568,160,408,1544,1200,1072,176,544,284,1556,272],[]),
(0x22251452a519034c8503e80,[0x92419da0331c0,0x8c14b40c191c0,0x2140290275b5c0,0x4064286d12dc0,0x2d013b143015c0,0x150c235693a9c0,0x38ec2204d180a0,0x39a4089002b0c0,0x8c41b9a748400,0x38206a06413140,0x388d3894c40120,0x38ec0204149160,0x212b534c03b080,0x20a45b9a0530e0,0x3820620c713560,0x38040a8ed12d00,0x39812b46a5a500],[20535,20531,20515,20511,180,540,53,5,16,49,33,9,29,1,24623,17,308,25,45,13,41,37,428,21,24619,808,256,304,1696,1672,24615,676,912,1580,1700,1568,1304,1172,1420,1544],[0x56b94c42c461a48708028c00107,0x56854332c086248770828c01184,0x50b46a32d246010770828c02114]),
(0x2c0cfc2786180000061b31e,[0x10a74394668520,0x25073088128c00],[16423,34,20511,26,20503,18,24631,37,160,2,29,5,10,13,436,21,41,53,45,692,936],[]),
(0x33cf301fe7803036180000,[0xc41214ee32000,0xc49214ed30500,0x8674240e094c0,0xc474242b014c0],[20519,34,20511,26,20503,18,10,2,37,20495,29,21,5,152,144,28727,896,1168,13,640,928,53,41],[]),
(0x340043c66067f000061b300,[0x25073088128c00,0x4082904b1b5c0,0x35c431c2c008a0],[16439,16419,1588,1200,928,26,33,664,18,29,2,5,20487,21,384,10,45,37],[]),
(0x481442b0520b30c02760f0c,[0x1d8a5952d309c0,0x212b534c03b080,0x188c0a969035c0,0x2cac410e0135c0,0x3545090e8199c0,0x3167018a9111c0,0x1d854a963119c0,0x156d11c83431c0,0x382968c0732140,0x38015a12d30880],[20535,20531,20527,20523,20511,25,24579,53,45,29,680,41,21,1152,49,13,9,1,33,532,17,37,5,24611,796,560,1460,1708,552,1692,820,1572,932,672,1436,1688,1432,1676,1668,1284,1408],[0xe6b16a4a0e62906208028e01430,0xe52d8d424a43986208028e028c0])]

set_option maxRecDepth 9999 in
private def La_1 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_0_0 : ∀ p ∈ mp da_0_0, St 0 1 [(10, 2286572151)] 0 La_1 p :=
  bat_ok (by decide) (by decide) da_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_0 : (mp da_0_0) = [0] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_1 : Cov 0 0 [(10, 2286572151)] 1 La_1 :=
  step (W := 1) (by decide) (by decide) s0 (ea_0 ▸ ga_0_0)

set_option maxRecDepth 9999 in
private def La_2 : List ℕ := [1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_1_0 : ∀ p ∈ mp da_1_0, St 0 1 [(10, 2286572151)] 1 La_2 p :=
  bat_ok (by decide) (by decide) da_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_1 : (mp da_1_0) = La_1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_2 : Cov 0 0 [(10, 2286572151)] 2 La_2 :=
  step (W := 1) (by decide) (by decide) ca_1 (ea_1 ▸ ga_1_0)

set_option maxRecDepth 9999 in
private def La_3 : List ℕ := [6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_2_0 : ∀ p ∈ mp da_2_0, St 0 1 [(10, 2286572151)] 2 La_3 p :=
  bat_ok (by decide) (by decide) da_2_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_2 : (mp da_2_0) = La_2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_3 : Cov 0 0 [(10, 2286572151)] 3 La_3 :=
  step (W := 1) (by decide) (by decide) ca_2 (ea_2 ▸ ga_2_0)

set_option maxRecDepth 9999 in
private def La_4 : List ℕ := [30,56]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_3_0 : ∀ p ∈ mp da_3_0, St 0 1 [(10, 2286572151)] 3 La_4 p :=
  bat_ok (by decide) (by decide) da_3_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_3 : (mp da_3_0) = La_3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_4 : Cov 0 0 [(10, 2286572151)] 4 La_4 :=
  step (W := 1) (by decide) (by decide) ca_3 (ea_3 ▸ ga_3_0)

set_option maxRecDepth 9999 in
private def La_5 : List ℕ := [504,348,960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_4_0 : ∀ p ∈ mp da_4_0, St 0 1 [(10, 2286572151)] 4 La_5 p :=
  bat_ok (by decide) (by decide) da_4_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_4 : (mp da_4_0) = La_4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_5 : Cov 0 0 [(10, 2286572151)] 5 La_5 :=
  step (W := 1) (by decide) (by decide) ca_4 (ea_4 ▸ ga_4_0)

set_option maxRecDepth 9999 in
private def La_6 : List ℕ := [7672,12760,16320,31744]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_5_0 : ∀ p ∈ mp da_5_0, St 0 1 [(10, 2286572151)] 5 La_6 p :=
  bat_ok (by decide) (by decide) da_5_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_5 : (mp da_5_0) = La_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_6 : Cov 0 0 [(10, 2286572151)] 6 La_6 :=
  step (W := 1) (by decide) (by decide) ca_5 (ea_5 ▸ ga_5_0)

set_option maxRecDepth 9999 in
private def La_7 : List ℕ := [507840,1576734,2064384,638720,802240,1047552]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_6_0 : ∀ p ∈ mp da_6_0, St 0 1 [(10, 2286572151)] 6 La_7 p :=
  bat_ok (by decide) (by decide) da_6_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_6 : (mp da_6_0) = La_6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_7 : Cov 0 0 [(10, 2286572151)] 7 La_7 :=
  step (W := 1) (by decide) (by decide) ca_6 (ea_6 ▸ ga_6_0)

set_option maxRecDepth 9999 in
private def La_8 : List ℕ := [31965120,201581048,140918720,66059264,266338304,108920862,146280220,134184960,118463488,101694464]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_7_0 : ∀ p ∈ mp da_7_0, St 0 1 [(10, 2286572151)] 7 La_8 p :=
  bat_ok (by decide) (by decide) da_7_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_7 : (mp da_7_0) = La_7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_8 : Cov 0 0 [(10, 2286572151)] 8 La_8 :=
  step (W := 1) (by decide) (by decide) ca_7 (ea_7 ▸ ga_7_0)

set_option maxRecDepth 9999 in
private def La_9 : List ℕ := [8387558400,51556130296,41003752952,13722170112,68451041280,27900510712,37782544856,60145033720,5778062976,51572654016,17045618688,34357641216,8538316800,25902940160,30197383168,32344604672]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_8_0 : ∀ p ∈ mp da_8_0, St 0 1 [(10, 2286572151)] 8 La_9 p :=
  bat_ok (by decide) (by decide) da_8_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_8 : (mp da_8_0) = La_8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_9 : Cov 0 0 [(10, 2286572151)] 9 La_9 :=
  step (W := 1) (by decide) (by decide) ca_8 (ea_8 ▸ ga_8_0)

set_option maxRecDepth 9999 in
private def La_10 : List ℕ := [0x1f1f3effc00,0x1800fe07bfc0,0x1c00771c1df8,0x130c01e7bfc0,0x781f3e39c00,0x3f3f7ff8000,0x1ff000000000,0xc7f80001df8,0x130c02760f1e,0x123c0276431e,0x2c98c038dd8,0x33331e7b300,0x540f7940cc0,0x1f78f039c00,0x1500f671b300,0xffff0000000,0x3ff80e38000,0x4c8cc01e1d8,0x118c01f83dc0,0x918cc03e198,0x1308c26fbc00,0x1c00f6183fc0,0x138077ff8000,0x26158662680,0xcff00003fc0,0x1801fc0ffc00,0x7f7ffe00000,0xc07f7e00000,0x3fcf6180000,0x9f7fc000000,0xf07f1e00000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_9_0 : ∀ p ∈ mp da_9_0, St 0 1 [(10, 2286572151)] 9 La_10 p :=
  bat_ok (by decide) (by decide) da_9_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_9 : (mp da_9_0) = La_9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_10 : Cov 0 0 [(10, 2286572151)] 10 La_10 :=
  step (W := 1) (by decide) (by decide) ca_9 (ea_9 ▸ ga_9_0)

set_option maxRecDepth 9999 in
private def La_11 : List ℕ := [0x7e3f3f7ff8000,0x6000ff01e7bfc0,0x700700f1e7bfc0,0x780070771c1df8,0x60ec0c071c1df8,0x31ff000007bfc0,0x4c18027b03e1f8,0x487800fe063fc0,0x4718027b1381f8,0x7000f70e07bfc0,0xe1c0135860f1e,0x5073043e06331e,0x780073871c1df8,0xb130c01e3bdc0,0x78030301e7bfc0,0xf0781f3e39c00,0x1606c73860031e,0x1606c1f1e98c00,0x5803c4f1f80cc0,0x1f03f3f0e38000,0x6001fe03effc00,0x4c1801f3effc00,0xfe7f7ffe00000,0x3ffff000000000,0x1e073bc066001e,0x38ff8000001df8,0x20b30c02760f1c,0x1492cc0311c0de,0x1892cc0311c0de,0x24b23c0276431c,0x622c98c038998,0x2a0f0a0061b31e,0x66f0ac0678300,0x130540f4940cc0,0x1501f78a039c00,0x2a0540f7940cc0,0x1601f7c9818c00,0x7ef0f01e78000,0x5401f78b039c00,0x7ef8f80e38000,0x7ec3b319e0000,0x341500f271b300,0x1feffff0000000,0x300ff7f0000000,0xff8f70e000000,0x461800fc09bf00,0x13118c00f83dc0,0x2a04c8cc01e1d8,0x461801fc0fbc00,0x4c118277ef8000,0x222918cc03e198,0x7001f60c0ffc00,0x4e00f7ffe00000,0xfff00f1e00000,0x33fe00000ffc00,0x6003fc07ff8000,0x27effc00000000,0xff9f60c000000,0x23effe00000000,0x3e0ff0f0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_10_0 : ∀ p ∈ mp da_10_0, St 0 1 [(10, 2286572151)] 10 La_11 p :=
  bat_ok (by decide) (by decide) da_10_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_10 : (mp da_10_0) = La_10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_11 : Cov 0 0 [(10, 2286572151)] 11 La_11 :=
  step (W := 1) (by decide) (by decide) ca_10 (ea_10 ▸ ga_10_0)

set_option maxRecDepth 9999 in
private def La_12 : List ℕ := [0x1f87e3f3f7ff8000,0x30003fe01f3effc00,0x38001ef0f01e7bfc0,0x2387000f0f1e7bfc0,0x3801c01f1f3effc00,0x3c001e0f70e07bfc0,0x303870383f7ff8000,0xf831f8f00007bfc0,0x3f8fe7f7ffe00000,0x187fe000001e7bfc0,0x26060047b80fc1df8,0x24c6007887c039df8,0x243e0047b881c1df8,0x219e000ff01e7b300,0x7070058270e3e1f8,0x281d81300c1e7bfc0,0x24c4c11887c039df8,0xe06608c0c07e0cde,0xa66608c808780cde,0xb878013035860f1e,0x1e0780070771c1df8,0x3019e130cc061b31e,0xe00e6bc3c066001e,0xb060ec08070c1df8,0x2c00cef8780e001f8,0xe3bf1f8000001df8,0xf01cf780730001f8,0x1c7fe00000007bfc0,0xb04c18007b03e1f8,0x1064c18027b03e1d8,0x30c0c18027b03e1f8,0xa84e18023981b31e,0xc84e18023981b31e,0xe0487800f6063fc0,0x10a487800fe063ec0,0x10ac87800fe063e80,0x10e487800fe063cc0,0x10e4878033998301e,0x12a499800fe01bec0,0x281d800fcc6183fc0,0x20a487800fe063ec0,0xe199ff00c0003fc0,0x318087800fe063fc0,0x544718027a1381f8,0xc44718027a1381f8,0x33010f1887c0c61f8,0x2284598033991831e,0x23c6006798ce001f8,0x1607000f70607bfc0,0x307b018070e07bfc0,0x2c04c0876730c61f8,0x24c4c087e700c61f8,0x3c001e7070e07bfc0,0x228e1c0135840f1c,0x4a0e1c0135060e1e,0x78660438c066331e,0xad073043e06321c,0x4ad073043c06321c,0xc1d073040e06331e,0xca5193048c018cde,0x1285070c439903fc0,0x12a519034c8703ec0,0x278207f00c061b31e,0x260600271f4efe000,0x320b130c01e1adc0,0x1e078030301e7bfc0,0x33801e0f7ffe00000,0x6398e3f3f71c0000,0x16009e0f736603300,0x14189e4c73e003300,0x1503c140070ec61f8,0xc6387330061e001e,0xa81606c23860031e,0x1481606c73860031e,0xe0178f333006001e,0xb8178f383006001e,0xc609e3f436780000,0x62160631f16c3000,0x1481606c1f1e98c00,0xb018e3f1f70c0000,0x7e21ecff00000cc0,0x1885800f636663300,0x2c00ce9f1fc0c6000,0x2885800f636663300,0xc78fe7f70e000000,0x18ffc000003effc00,0x2606004fb01f83fc0,0x38003ee0e03effc00,0x584c1801f1efbc00,0x3c00c0601f3effc00,0x30007fc03f7ff8000,0x2606003f3f7ff8000,0x7f9feffff0000000,0xffbffff000000000,0x99c78c3cc618001e,0x20a1864fb31983200,0xc393f6718c0c6000,0x3ff1e7070e000000,0x8520b30c02760f0c,0x102a0b30c02760f1c,0x30520b30c02760f0c,0x621492cc0311c0de,0x2849492cc0311c0d6,0x3c3c147183e01c00,0x13006690ac0678300,0x2a0066f0ac0678300,0x39be13c031e60000,0x981501f48a039c00,0xa807ef0a01e78000,0x1501501f78a039c00,0xb007ef8980e38000,0xa807ef0ac0678000,0x1501601f7c9818c00,0x1902a0540f7940cc0,0x1501581f7ca018c00,0xb007ee78730c0000,0xb807efc8c0618000,0x3fbc1e01f3e00000,0x2a007ef0b01e78000,0x3fbe1f00f1e00000,0x3fb317807ce00000,0x1a05401f38b039c00,0x2a007ef8b80e38000,0x3fb311f60ce00000,0x34007e43b319e0000,0x3000ff807ffe00000,0x26007effff0000000,0x2306001fc070f9c00,0x98461800fc0fbc00,0x15013118c00f83dc0,0x98479800fc0f8c00,0x2306003fc07ef8000,0x2604604f7f7e00000,0x260470477f7e00000,0x27003effff0000000,0x27801effff0000000,0x7ffc01f1f0000000,0x19ff8000007ff8000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_11_0 : ∀ p ∈ mp da_11_0 ++ (mp da_11_1 ++ (mp da_11_2)), St 0 1 [(10, 2286572151)] 11 La_12 p :=
  st_append (bat_ok (by decide) (by decide) da_11_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_11_1 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_11_2 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_11 : (mp da_11_0 ++ (mp da_11_1 ++ (mp da_11_2))) = La_11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_12 : Cov 0 0 [(10, 2286572151)] 12 La_12 :=
  step (W := 1) (by decide) (by decide) ca_11 (ea_11 ▸ ga_11_0)

set_option maxRecDepth 9999 in
private def La_13 : List ℕ := [0x1fc3f8fe7f7ffe00000,0x30000ffc01f1f3effc00,0x3800f003e1f1f3effc00,0x23838003e1f1f3effc00,0x3c000781ef0f01e7bfc0,0x31c1c07000f0f1e7bfc0,0x303d80600f0f01e7bfc0,0x71c1f87e3f3871c0000,0x187ff0000001f3effc00,0x26030011f700fe07bfc0,0x27030018f380771c1df8,0x241f0018f38c071c1df8,0x24c30021ef0c01e7bfc0,0x21e30003fe01f3e39c00,0x23c30011f708f007bfc0,0x38000fbc1e01f3effc00,0x7038008eb8380fc1df8,0x2862c00f1e0070e39df8,0x281e6020fc03871c1df8,0x2862c040e6078f039df8,0x20cf8001ef0f01e7b300,0x3c00079e0f0f01e7bfc0,0xe028c4c00707f039df8,0xc0e985800c0c1e7bfc0,0xa628c4c00787c039df8,0x703801604f0f1f83fc0,0x3381806001f1f3effc00,0x24c2604610fc01e7bfc0,0x3c00701c01f1f3effc00,0xe03302301807f039df8,0xa63302310087c039df8,0xe033010e076730c61f8,0xc0f6001e0ccc6183fc0,0xb83c004e0758303e1f8,0x1e03c001e0f70e07bfc0,0x2860f04cf80070ec61f8,0x3e000781e7070e07bfc0,0x1c00e181ef0301863fc0,0x180ce1a18f0301863fc0,0xcc0e1e1ec0001863fc0,0xe0303930181fc0ffc00,0xf03219180c0f6183fc0,0xc63039308087c0ffc00,0x181f03870383f7ff8000,0x3800c383fe01830ffc00,0x3060c3c0fe01830ffc00,0x2980c3c3f801830ffc00,0x303c380e07f7ffe00000,0x19823c00f9867ce001f8,0x9e23c40f8067ce001f8,0xe00bc1ce670730001f8,0xb00dc38f070001c1df8,0x2c007c38ec7380001df8,0xfc1c7f1e0000007bfc0,0x30001ff803f3f7ff8000,0x3800e007e3f3f7ff8000,0x3fc7f9feffff0000000,0xf00e3df007380001df8,0xe60fc70e60000039df8,0x1c3ff800000001e7bfc0,0x10c26060053ac2760f1e,0x308c6060053ac276431e,0xa827060058873039df8,0xc827060058873039df8,0xe024c6007807c039df8,0x10c2466006c93c098f1e,0x108e466006c93c09c31e,0x10b24c6007887c038dd8,0x11c2466003cc36060cde,0x12c2706006c931898f1e,0xc825c60058878039df8,0x128e49e0053ac816431e,0xd0266600833c6180cde,0x3c00079e033331e7b300,0x114207e0033cc671b300,0x115207e003cc37940cc0,0x113219e000ff01e1b300,0x214207e0033cc671b300,0xccd87fe000001e7b300,0x230707005827063e1d8,0x540707004c23261b31e,0x15681d81300c1e53e80,0x542985810c03671b31e,0x50e81d81300c1e63fc0,0xb24c4c11887c038dd8,0xae4c4c11887c0391e0,0x2b24c4c118878038dd8,0xa827043140873039df8,0xa624c4c10087c039df8,0xaa24c4c110878039df8,0x1502464610c8361e0cde,0x14c27041960831898f1e,0x450e0606b020199b21e,0x30c106198c3fc0000cde,0x940e0618a0300760cde,0x454a66608c808780c9c,0x30c10658103f01860cde,0x60ca66608c008180cde,0x73278419c3300000cde,0x114b878013035840f1c,0x514b878013025840f1c,0x3c00218668c3c67e001e,0x650b878013035060e1e,0x1054b878013035860e1c,0x10c0b878013035860f1e,0x10d0b87801c0c461a0de,0x7c3980868c0c0660cde,0x3014b878013035860f1c,0x1c0166198033c6180cde,0x71ce3bf1f8000001df8,0x1501e0500070771c1df8,0x15306187c033610321e,0x953061878033610321e,0x943181990cc36100cde,0x90f019e130cc060331e,0x1503018790cb01e78cc0,0x15431801f038c671b300,0x1433019e130c0061b31e,0xfc3981980303061b31e,0x19431801f03cc671b300,0x2503018790cb01e78cc0,0x254301999c02c6100cde,0x2c0c787983030061b31e,0x450e009eb3231983200,0x4cd1e1f8c3cc000001e,0x940e009eac3c0700cc0,0x3800e00e6bc3c066001e,0x301d804c09878ce001f8,0xa80b060e408030c1df8,0x160233c00f8780e001f8,0x78233e00f8180e001f8,0x1882c003ed8780e39c00,0x2c001fbf0f8070e38000,0x2882c003ed8780e39c00,0x1fdc7f1e7070e000000,0x99e3c30f9860c0001f8,0x1600f00cf780730001f8,0x1c00f01ce780730001f8,0x20c0c613f6c13c098c00,0xce09fdf007c00e38000,0x845064c18027b03e198,0x1031064c18027b03e1d8,0x3045064c18027b03e198,0x3441064c18027b03e1d8,0x3840060c18027b03e1d8,0x2a30c0c18027a03c1f8,0x9830c0c18027b03e1f8,0x7833010f180730c61f8,0x21e30010f1867f0001f8,0x25030c0c18027b03e1f8,0x2814a84e18023981b31c,0x2830a84e18023981b31e,0x2890a84e18023981a31e,0x2850e0499800f601bec0,0xf0281d800f0c6183fc0,0x240f06067c0306778300,0x8a10a487800fe061ec0,0x20a50a487800fe061ac0,0x10b241e001fe038fcc00,0x30a10a487800fe061ec0,0x34810a487800fe063ec0,0x1708787fcc306718000,0x38800a087800fe063ec0,0x4550ac87800ae063e80,0x4990ac878009e062680,0x6050ac87800ee063e80,0x7410ac87800f4063e80,0x8d10ac87800fe062e80,0x1152864063c337f58000,0x10510ac87800fe063e80,0x16410ac87800fc063e80,0x7410e487800f4063cc0,0x8d10e487800fe062cc0,0x113281c600f3c7f98000,0x10710e487800fe063cc0,0x10e243e001fe030f9c00,0x240f181870cc0198331e,0x10d10e4878033998201e,0x2512a499800fc01bec0,0x3512a499800f401bec0,0x5212a4998007e01bec0,0x5a12a4998007e019ec0,0x12a24c6001fe00efdc00,0x8852a499800fe01bac0,0x24c306067c00f6778300,0x154298418330f7f78000,0x10512a491800fe01bec0,0x14512a491800be01bec0,0xd02e04608333186331e,0xd4298418230f7f78000,0x2862c003f8760c0ffc00,0x114281c18333c7f78000,0x113281c60c3f0180331e,0x2862038f0677ffe00000,0x30c081d800fcc6183fc0,0x10a20a487800fe061ec0,0x160318087800fe063fc0,0x23c08199ff00c0003fc0,0x28c0c44718027a1381f8,0xa830c10f408730ffc00,0xa633010f0087c0c61f8,0x330087c610fc06183fc0,0x3180c3c318760c0c61f8,0x18830c10f408730ffc00,0x18633010f0087c0c61f8,0x30e083d8107387ff8000,0x24832010f1887c0c61f8,0x24a32010f1887c0c41f8,0x380067a60f0cf0003fc0,0xc41607000f60607bfc0,0x2c0067be0f00f0003fc0,0x1181607002758303e1f8,0x1301606000f70607bfc0,0x2441607000f60607bfc0,0x2c00607000f70607bfc0,0xe3df87e00000007bfc0,0xe02c04c0076730c61f8,0x10c2c0418931fc0fbc00,0x278103bcf980000c61f8,0x3060c04c0876730c61f8,0x8a24c4c087e700c41f8,0x150246460c3b3006331e,0x26623030fe70000c61f8,0x3c000f9c0e0e03effc00,0x1c036001e30cf6183fc0,0x18c36001f00cf6183fc0,0x2c021c20e3fc07ff8000,0x23c0079feffff0000000,0x128228e1c0135800f0c,0x5c61e064cb01983e00,0x15478660438c064321c,0x130078660438c066331e,0x283260219c030611b2c6,0x6484ad073041c06321c,0x45e864868cc06183e00,0xb0f019e130cc000331e,0x280e1e2070cb01ff8000,0x1141285070c439903fc0,0x11412a519034c8703ec0,0x11452a519034c8703e80,0x19021e3013c03679801e,0x180e78201f00c061b31e,0x31804383ee77f3000000,0x1600738ce9f1f00c6000,0x140c679983f3c6180000,0x1e03c00c0601f3effc00,0x7c0f80fe7f0f1e00000,0x150198460c0801e7bfc0,0x16004f83ef8780039c00,0x14604f90ef8e00039c00,0xc41600e6236c780001e,0x43ce6267f000061b300,0xd014189e0c33e003300,0xb31e19e6303c000001e,0x2cc007b66c30c19e0000,0xf00e7de00f300003fc0,0x1c7ff000000003effc00,0x1062606004fb01f83dc0,0x30c0606004fb01f83fc0,0x16038003ee0603effc00,0x307d80600e0e03effc00,0x26030009e3f4f7f80000,0x320584c1801f0ebbc00,0x33800f83effff0000000,0x18ffe0000003f7ff8000,0x26030013f601fc0ffc00,0x38001fb81c03f7ff8000,0x582606003f1f7ef8000,0x3c00601803f3f7ff8000,0x30003ff007f7ffe00000,0x2603000fe7f7ffe00000,0x7fcffbffff000000000,0x1c0099878c3cc618001e,0x10a20a1864fb31981200,0x42b0520b30c02760f0c,0x326849492cc021140d6,0x30d38518033f6060000,0x6c061d18330f01e0000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_12_0 : ∀ p ∈ mp da_12_0 ++ (mp da_12_1 ++ (mp da_12_2 ++ (mp da_12_3 ++ (mp da_12_4 ++ (mp da_12_5))))), St 0 1 [(10, 2286572151)] 12 La_13 p :=
  st_append (bat_ok (by decide) (by decide) da_12_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_4 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_12_5 (by decide +kernel))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_12 : (mp da_12_0 ++ (mp da_12_1 ++ (mp da_12_2 ++ (mp da_12_3 ++ (mp da_12_4 ++ (mp da_12_5)))))) = La_12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_13 : Cov 0 0 [(10, 2286572151)] 13 La_13 :=
  step (W := 1) (by decide) (by decide) ca_12 (ea_12 ▸ ga_12_0)

set_option maxRecDepth 9999 in
private def La_14 : List ℕ := [0x1fc1fc3f8fe7f7ffe00000,0x60000ffe007e3f3f7ff8000,0x700007df07c01f1f3effc00,0x78007800f83e1f1f3effc00,0x7000f001f87e3f3f7ff8000,0x780007c0fbc1e01f3effc00,0x7c0003c079e0f0f01e7bfc0,0x603dc03801e0f0f01e7bfc0,0x47038001f87e3f3f7ff8000,0x6381c038003e1f1f3effc00,0xfc01fc3f8fe0f0f1e00000,0x1f8187f0f800001f3effc00,0x3fc3fc7f9feffff0000000,0x307ff80000001f1f3effc00,0x4c0300087de00ff01e7bfc0,0x4e03000f841e700f1e7bfc0,0x49c3000f841f800f1e7bfc0,0x483f00087de100f01e7bfc0,0x4f0300063e70070771c1df8,0x4c1f00063e70c0c071c1df8,0xe03800b811e0f0fe07bfc0,0x5302c021c00ec7c771c1df8,0x501ec021c180c7c771c1df8,0x50c2c00787800f0f1e7bfc0,0x41e3800f003e1f1f3e39c00,0x49c26023841f800f1e7bfc0,0x1c028c26001e0ff01e7bfc0,0x1862982c000e071f3effc00,0x14c28c26001f0fc01e7bfc0,0x1c033011c07007f80e39df8,0x18636003c0c1e0070e39df8,0x1703c002380eb8380fc1df8,0x3c03c000781ef0f01e7bfc0,0x601cf0260670070771c1df8,0x40cfc000781ef0f01e7b300,0x3801660c380e7860c039df8,0x300dcc186018c0c01e7bfc0,0x2861660c3c0e6060c039df8,0x1c030e16018007f80e39df8,0x186301dc03006078f039df8,0x1e03461300c00707f039df8,0x17030e16040107380e39df8,0x1f02f020387038380e39df8,0x31c31c1c07000f0f1e7bfc0,0x606181f303018078f039df8,0x5300ce383870c0c00e39df8,0x1c0071d7c1f007380001df8,0x160303d80400f0701e7bfc0,0x3c01c1c63870c0c071c1df8,0x38619e0f030180070e39df8,0x580063df83e00f00007bfc0,0x1c3dfc3f800000001e7bfc0,0x71c71c1f87e3f3871c0000,0x3c014cc07818f0c01e7b300,0x1fcfc1f87e00f0f1e00000,0x70000fc63e70c7c771c0000,0x63000fe03e70c7c771c0000,0x1e00e3ef801e7000007bfc0,0x1f00f1f9c00e000071c1df8,0x1cc1c3df818000001e7bfc0,0x387ff8000000001f3effc00,0x16026030001f700fe07bfc0,0x21826030014f5827b03e1f8,0x610c6030011f700fe063fc0,0x60e06030014f5827b1381f8,0x61c06030011f700fe07bfc0,0x15027030010f380771c1df8,0x19027030010f380771c1df8,0x1c027030018e380771c1df8,0x23024c3000e78c43666331e,0x220e4c3000e78c43e06331e,0x21324c3000e78c43e60331e,0x21c2703001a72c135860f1e,0x25827030018f380770c1df8,0x620c4c3000e78c43e06331e,0x61304c3000e78c43e60331e,0x60e07030018f380771c1df8,0x1602663000f107600e39df8,0x1a02663000f107600e39df8,0x218241f0018f38c070c1df8,0x21c244f001a72cc05860f1e,0x216241f0018f38c07101df8,0x238241f000cf98600ec61f8,0x270250f000e78c30666331e,0x260e50f000e78c30e06331e,0x253250f000e78c30e60331e,0x501ec0063f80383871c1df8,0x418241f0018f38c070c1df8,0x1c1cf1f9c180000071c1df8,0xd027030021eb0301e7bfc0,0x19027030021eb0301e7bfc0,0x1c024c30001ef0c01e7bfc0,0x21824630024ed8c04e3e1f8,0x21624c30021ef0c01e3bdc0,0x23824630030e78603039df8,0x6c0103c7878030301e7bfc0,0x63004c30021ef0c01e7bfc0,0x780007cf00f0781f3e39c00,0x22c21b3000e78c73860031e,0x19023c30011f308f007bfc0,0x22e23630014f58a701381f8,0x660083e3841f8070e07bfc0,0x45022e30018f388701c1df8,0x47c3000c7ce18f00007bfc0,0x2c038000fbc0e01f3effc00,0x607d803003c1e01f3effc00,0x580260107b1e7070e07bfc0,0x5302c0063e0e383871c1df8,0x50c2c0207980f0f01e7bfc0,0x41e38000fbc1e01f3e39c00,0x49c260107f1e0070e07bfc0,0x780007cf03c1e01f3effc00,0x4c0703800a6ac0c2760f1e,0x9807038008e98380ec1df8,0x608c703800a6ac2c276431e,0x6070703800a6ac2c2764c1e,0xf0330083c70073871c1df8,0x2c2982c00d98c130698f1e,0x28e982c00d98c13209c31e,0x2b2862c00f1e0070638dd8,0xac2982c00d90c130698f1e,0x1a02e023023078070e39df8,0x1862862c00c1e0070e39df8,0x1a82982c00b118070e39df8,0x220e83218319b04381e0cde,0x24c283260078f0cc0618cde,0x601c862c00f1e0070e39df8,0x620c83218319b04381e0cde,0x1c284e60227c02c5860f1e,0x18e84e60227c02c586431e,0x17284e60227c02c5904c1e,0x11c284e60207c02c5860f1e,0x1382a623023160070e39df8,0x1a02a623023160070e39df8,0x1862a623030160070e39df8,0x190281e6020f803871c1df8,0x1b0281e6020f003871c1df8,0x260281e3020f6018cec61f8,0x270290e18287300c666331e,0x246281e3020f6080cec61f8,0x2a0e90e18287308ce06331e,0x501e70103f80383871c1df8,0x460281e3020f6018cec61f8,0x446281e3020f6080cec61f8,0x458281e6020fc01870c1df8,0x2c1dc1e60070c0c071c1df8,0x2b2862c040e6078a038dd8,0xa82982c040e1878b039df8,0xa62862c040e6078c039df8,0x1282982c040e1878b039df8,0x1862862c000e6078f039df8,0x2302832184878073666331e,0x22c298206427801f1efbc00,0x24c283260606300c79e0cde,0x5e0201f300301878f039df8,0x44c283260606300c79e0cde,0x5420f380066cc8c671801e,0x55203f80078c3837940cc0,0x5520cf8001ef0a01e5b200,0x15420f380046cc8c671801e,0x1702c3260406303079e0cde,0x1702c0e6001ecc0c6183fc0,0x7c0003c19866f0f01e7b300,0x25420ce061e0fcac061801e,0x24320ce6001ecfc36183300,0x254230e060663f2f7960000,0x44320ce6001ecfc36183300,0x454203f80066cc8c671b300,0x30cf03d80600f0f01e7b300,0x580270103b8e383871c1df8,0x53020e203e003f3f7ff8000,0x7c0003c781e0f0f01e7bfc0,0x4c0e02864c01303d898f1e,0x5062180c3b0ff8000039df8,0x154c0e985800c0c1e53e80,0x540c0e865803020671b31e,0x550c3281d8030207940cde,0x550c0e985800c081e5bec0,0x5c0c0e86460c0807860cde,0x50c23018661803031e7bfc0,0xb0a628c4c00787c038dd8,0xf0a32864c01393c098c1e,0x4b0a628c4c00783c038dd8,0xd00a3286460038361e0cde,0x2a00a628c4c00787c039df8,0x460703801604f071f83dc0,0x70008c08799ecff00003fc0,0xa807038013047270ec61f8,0x60c0703801604f0f1f83fc0,0x1cc2cc207980c0c01e7bfc0,0x3383381806001f1f3effc00,0x1f81c7f8f80000003effc00,0x1624c2604610fc01e3bdc0,0x5624c2604610f801e3bdc0,0x1502702185010f301e7bfc0,0x14c24c2604010fc01e7bfc0,0x15424c2604410f801e7bfc0,0x2a02462304310760f039df8,0x29827020c58107184e3e1f8,0x50c0f038798030301e7bfc0,0x68004c2604610fc01e7bfc0,0x1c033008781ecf306183fc0,0x18636000f80f8760c0ffc00,0x1e03601300c01f1f3effc00,0x7000f01879e030301e7bfc0,0x7c0007c0f9c0e0e03effc00,0x8c0e03062c04013d898f1e,0x6181060cc30ff8000039df8,0x1280e030c2806007b039df8,0x1e027820c00e78183039df8,0x8b0a63302310087c038dd8,0x6181062c040fe0183039df8,0x1600a63300310007c039df8,0xe627820c70e60000039df8,0x618081cc3bcf980000c61f8,0x950c330187820337f58000,0x950c336001e03c36103ec0,0x630003d8679803036183fc0,0x1430c0f600060cc06183fc0,0x1c0ef00079980c0c6183fc0,0x230b83c004e0758203e1d8,0x830b83c004e0358303e1d8,0xa30b83c004e0358203e1d8,0x780021c33a307867f0001f8,0xca0b83c004e0750303c1f8,0x1340b83c0046134c181b31e,0x6030b83c004e0758303e1d8,0x17839804380f180730c61f8,0x3801660cc00e7860c039df8,0x3800e1cc38ce1860c0c61f8,0xe3ce3df87e00000007bfc0,0x2a01e028001e0f70e07bfc0,0x386219cc03c1e0070ec61f8,0x3e03e000781e7070e07bfc0,0xa62e003c43e601f0e39c00,0x586078333b0180070ec61f8,0x541c0087866cc80671b300,0x941c009e0668cc0671801e,0x130cc3df866000001863fc0,0x4151c0087878c3c07940cc0,0x15183087a60c3c07940cc0,0x14d80c87a60ccc06703300,0x14d8c09e206ccc0670001e,0x15580ce1a18f0301843e80,0x55183087a60c3807940cc0,0xd0180c99a18b0801e7b300,0xcc180ce1a18c0001863fc0,0x130dc31f806003031863fc0,0x19418c09e2068cc0671801e,0x454180c87a60cc80671b300,0x454180ce1a60cc0c610331e,0x550cc0e1e1ec0001843ec0,0x130f03de060030301863fc0,0x150f03219180c0f6103ec0,0x854f0321918080f6183e80,0xa50f0326106030f4183ec0,0x640c8306619ef0f00003fc0,0x1150f03219100c0f6103ec0,0x1540f03219403023186331e,0x500cf03219180c0f6183fc0,0x700003c78660c3c31863fc0,0x600d03078660c3c31863fc0,0x30c303c60600c3c31863fc0,0x20cf03c60660c3c31863300,0x3800e60cc03e60070effc00,0x3c00b306601e30f0061bfc0,0x380cb306621830f0061bfc0,0x3060e61c040e60070effc00,0x2cc0b306661e00c0061bfc0,0x21e0e61c043e60070e39c00,0x466201f3033198070effc00,0x2c01f026000e073871c1df8,0x2c61a624000e0787c0ffc00,0x2a831800fc0f18678ec6000,0x4b0303039c87304f1e03300,0x331832c6087b0430783fc0,0x2c1982360278c73860031e,0x28d982360278c73a00031e,0x2b19823c00f986786001d8,0x41e181fcc0c06067ce001f8,0x1a019823c00f1867ce001f8,0x1a819823c00f18678e001f8,0x2a019823c00f1867ce001f8,0x2b018c21e0870c73666001e,0x2e019823c00e1867ce001f8,0x38019803c00f9867ce001f8,0x4301832c6087b0430783fc0,0x420d832c6087b0438183fc0,0x42c1c02f00266c0c1898f1e,0x42c1902360278c73860031e,0x63018c21e0878c73666001e,0x30e23e003f803f3f0e38000,0x28c9b2364278073a00031e,0x2b09e23c40f806786001d8,0xac09b236427001f1e98c00,0x2a009e23c40f0067ce001f8,0x2b008f21e4870073666001e,0x2a809e22c40f001f3e39c00,0x2e009e23c40e0067ce001f8,0x500c8f21e600c0cc679801e,0x63008f21e4878073666001e,0x13e23e203e003f3f0e38000,0x18e1c1e63800c0f80001df8,0x1500b00dc10f070001c1df8,0x1700be1e3c0e00380001df8,0x30fff00000003f3f7ff8000,0x4c030008fdc01fe03effc00,0x49830010fbc1801f3effc00,0x70000fde07803f3f7ff8000,0xe03800b013e1f1fc0ffc00,0x67018030007e3f3f7ff8000,0x7800700e007e3f3f7ff8000,0x60001ffc00fe7f7ffe00000,0x7000e003f8fe7f7ffe00000,0x7fc7fcffbffff000000000,0x3c0cc0b9d78438c066001e,0x131e3e183e70c0c00001df8,0x4300cc0b9d78438c066001e,0x1f00f1efc00e38000001df8,0xbc0ec0de4e60c43066001e,0x10150c26060053ac2760f1c,0x20c10c26060053ac2760f1e,0x60150c26060053ac2760f1c,0x305308c6060053ac276421e,0x309708c6060053ac276431c,0x5030a827060058873039dd8,0x5140a82706004c93181cf1e,0x41150c2466006c93c090f1c,0x42150c2466006c93c098f1c,0x61508e466006c12c09c31c,0xc1508e466006892c09c31c,0x109508e466006c93c09c31c,0x114108e466006c93c01c31e,0x11510b241e00639cc0440de,0x21510b241e00639cc0440de,0x614108e466006c93c01c31e,0x8b10b24c6005087c038dd8,0x8c50b24c6004887c038998,0xc210b24c6007087c038dd8,0x10c50b24c6007887c038998,0x11050b24c6007887c030dd8,0x11450b24c6007887c030d98,0x12310b24c6007887c038dd8,0x20950b24c6007887c0389d8,0x28910b24c6005887c038dd8,0x61050b24c6007887c030dd8,0x8551c24660028c36060c9c,0x29411c2466002cc36060cde,0x4c12c2706006c831898f1e,0xc812c2706004c931898f1e,0xcc12c2706004c831898f1e,0xe812c2706004c131898f1e,0x10152c2706006c931898f1c,0x20512c2706006c931898e1e,0x20552c2706006c931898e1c,0x20712c2706006c931898c1e,0x24512c2706006c831898e1e,0xa4128e49e0043ac816431e,0xa512b24e60048a3811c0de,0xa912b24e60058a3811c0de,0x113128e49e0053ac810431e,0x129528e49e0053ac816431c,0x4c4128e49e0043ac816431e,0x5050d0261e008c33618321e,0x543c0019998f0a0061b31e,0x543c0019998c383610331e,0x5c30c061e18c3831863fc0,0x35030c041c18333379e001e,0x3503c0041878cc8c6180cde,0x303f3c18060033331e7b300,0x45030c061e18c3831863fc0,0x454303078606f0a0061b31e,0x443330007e600f03679b300,0x4333c00079e03333061b300,0x4543800199980f0f671b300,0x403f0c061e18c3b319e0000,0x128114207e0033cc271b300,0x429114207e003cc33160cc0,0x628114207e0033cc271b300,0x5c00fc79e78c3831860000,0x51515207e003c827940cc0,0x95115207e0028c37940cc0,0xc1515207e0038c27940cc0,0xd1115207e0038837940cc0,0x40cf03078606f0ac0678300,0x126115207e003cc34940cc0,0x128115207e003cc33940cc0,0x128515207e003cc339408c0,0x12a115207e003cc32940cc0,0x12c115207e003cc31940cc0,0x134115207e003cc35940cc0,0x2d0115207e003c837940cc0,0x628115207e003cc33940cc0,0x85513219e000af01e1b200,0x40cf30007e600fc31863300,0x13411c207e0033cc461b300,0x4c4110e1e60023cc678001e,0x7303cc67fe00f030003300,0x5032c02600603c2b79580c6,0x19815681d81300c1e42680,0x60c15681d81300c1853e80,0x4a80542985810c03271b31e,0xb405c2985810c03461b31e,0x4982602304278013389f01e,0x3300ae4c4c1188740191c0,0x2c42b24c4c118878038998,0xac02b24c4c108878038dd8,0x608454a66608c008380c9c,0x300c454a66608c808780c9c,0x3204454a66608c808580c9c,0x4b00454a66600c800780c9c,0x15c4ce61c610fc01843200,0x1703c0026018b02319832c6,0x128114b878013035800f0c,0x7008114b878013035840f1c,0x5cb0f818980cb01983e00,0xac05c61e064cb01981200,0x3014514b878013025840f1c,0x45c70f81898b0201983218,0x453c002601eb0231f9b200,0x1943c002181ea03c1f60cc0,0x70c3cd661f8333c000001e,0x4153c002601eb0331f1b200,0x4303c00218668c3c67e001e,0x4343c0038078830f5878cc0,0x424650b878013025060e16,0x1054650b878013035060e1c,0x10d0650b878013035060e1e,0x10a9054b87801303586060c,0x209cb83c00580c532664318,0x6a010c0b878013035860f1e,0x1141c016611830c36100cde,0x2330f3181e7800006180cde,0x2501c01581e0038c061b31e,0x2c0071c63bf0f8000001df8,0x2b0071c83bf138000001df8,0x1fc1fdc7f1e7070e000000,0x2540953061878023610321e,0x19415431801f038c671b300,0x630c0f2065e00fcf0000cc0,0x5420f18199ecc8c6100cc0,0x1c1ef001f9f038380e38000,0x84f441064c18027b03e118,0x58402a30c0c18027a03c1f8,0xac7833010f180730c41e0,0x692890a84e18003901a31e,0x154f0281d800f0c6103e80,0x429014c8787fc3303160000,0x8a70a10a487800fe061ac0,0x8b30a10a487800fe060ec0,0x16407410ac87800f4063e80,0xd0d152864063c307f40000,0x213240f0007eb03c1f98000,0xdc113281c600f0c7e18000,0x213113281c600f3c7f98000,0x23401f08799f3cc04000cc0,0x62211412a519034c8703ec0,0x22251452a519034c8503e80,0x2c0cfc2786180000061b31e,0x33cf301fe7803036180000,0x340043c66067f000061b300,0x481442b0520b30c02760f0c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_13_0 : ∀ p ∈ mp da_13_0 ++ (mp da_13_1 ++ (mp da_13_2 ++ (mp da_13_3 ++ (mp da_13_4 ++ (mp da_13_5 ++ (mp da_13_6 ++ (mp da_13_7))))))), St 0 1 [(10, 2286572151)] 13 La_14 p :=
  st_append (bat_ok (by decide) (by decide) da_13_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_13_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_13_1 : ∀ p ∈ mp da_13_8 ++ (mp da_13_9 ++ (mp da_13_10)), St 0 1 [(10, 2286572151)] 13 La_14 p :=
  st_append (bat_ok (by decide) (by decide) da_13_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_9 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_13_10 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_13 : (mp da_13_0 ++ (mp da_13_1 ++ (mp da_13_2 ++ (mp da_13_3 ++ (mp da_13_4 ++ (mp da_13_5 ++ (mp da_13_6 ++ (mp da_13_7)))))))) ++ ((mp da_13_8 ++ (mp da_13_9 ++ (mp da_13_10)))) = La_13 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_14 : Cov 0 0 [(10, 2286572151)] 14 La_14 :=
  step (W := 1) (by decide) (by decide) ca_13 (ea_13 ▸ (st_append ga_13_0 ga_13_1))

set_option maxRecDepth 9999 in
private def La_15 : List ℕ := [0x7f83fc3fc7f9feffff0000000,0x180000fff001f87e3f3f7ff8000,0x1c001f000fc1f87e3f3f7ff8000,0x1e000f000fc1f87e3f3f7ff8000,0x1e00007c07df07c01f1f3effc00,0x1f0007807800f83e1f1f3effc00,0x18f038038000f83e1f1f3effc00,0x180fb003001f07c01f1f3effc00,0x1f80003c03c079e0f0f01e7bfc0,0x1c079c01c03801e0f0f01e7bfc0,0xc1fff000000007e3f3f7ff8000,0x1300600087ef003fe01f3effc00,0x13806000c3e7801ef0f01e7bfc0,0x12386000fc207f000f0f1e7bfc0,0x1207e000c3e78600f0f01e7bfc0,0x1380600107df01c01f1f3effc00,0x13c0600063f3801e0f70e07bfc0,0x1270600107df06001f1f3effc00,0x10f8600063f3831f8f00007bfc0,0x11f0600087ef043e001f3effc00,0x1c0000fdf03e007e3f3f7ff8000,0x380700043d781e00ff01e7bfc0,0x14c058007c33801e0f0f1e7bfc0,0x143858007c3c001e0f0f1e7bfc0,0x1407cc0103f801e0f0f01e7bfc0,0x14c0580203c383e1f00f1e7bfc0,0x11e0700031d9c670070771c1df8,0x1438580203cc03e1f00f1e7bfc0,0x107c700031d9c670c7c70001df8,0x1e00007cf81f07c01f1f3effc00,0x70066011c00781ff00f1e7bfc0,0x6606c010e00380ec7c771c1df8,0x6186c003c007f800f0f1e7bfc0,0x3c066011c10781e700f1e7bfc0,0x170047020e003bf1f8070e39df8,0x11e040e3c006398e070771c1df8,0x12384e021c207f000f0f1e7bfc0,0x3807000b808f83e1fe03effc00,0x19e030030001f87e3f3f7ff8000,0x14305800783c003e1f1f3effc00,0x10787000f001f87e3f3f1e78000,0x12704c023820fe001f1f3effc00,0x1e000f00f001f87e3f3f7ff8000,0x70066011c03801ff00f1e7bfc0,0x6186c003c0607800f0f1e7bfc0,0x700660083c07b1e7070e07bfc0,0x6606c0031c03e0e383871c1df8,0x6186c0103c07980f0f01e7bfc0,0x5c0780023c07ae0700fe07bfc0,0xf00780007c0fbc1e01f3effc00,0x103c780007c0fbc1e01f3e39c00,0x14381e0263f0001e0f70e07bfc0,0x1f00007c07cf03c1e01f3effc00,0xc03cf000e260670070771c1df8,0x4cc5e001e33000e0760c039df8,0x5e0730041c03c70073871c1df8,0x7c05e021c00781e0f70e07bfc0,0xf807c0003c079e0f0f01e7bfc0,0x18039f027031c00e073871c1df8,0x70051826000f83fe01f3effc00,0x53051826000fc3f801f3effc00,0x1f0007007001f87e3f3f7ff8000,0xe002cc0c3c079e0c0c01e7bfc0,0xc0c398181c03b01801f3effc00,0xa182cc0c3e07980c0c01e7bfc0,0x70061c1600c001ff00f1e7bfc0,0x66060e1c018000ec7c771c1df8,0x78068c13006001e0ff01e7bfc0,0x5c061c16020041e700f1e7bfc0,0xf005e0003cf80e0700f1e7bfc0,0xc706381c038003e1f1f3effc00,0x14c019c383c38301800f1e7bfc0,0x1c701c01c038003e1f1f3effc00,0x1f80fc01fc3f8fe0f0f1e00000,0xcc047c003f3831f8f00007bfc0,0x9e04ce001de3f8e000071c1df8,0x9980fc330187e1e00001e7bfc0,0x4f847c203f0031f8f00007bfc0,0x70017c0e3cc781e7000007bfc0,0x5801bc1c3e0780000f01e7bfc0,0x16000fc1c3d879e000001e7bfc0,0x7f0387f87c00000001f3effc00,0x180001ffe003f8fe7f7ffe00000,0x10f0780007c0f83e1f1f3effc00,0x1c001e001fc3f8fe7f7ffe00000,0x11c070001fc3f8fe7f7ffe00000,0xff87fc7fcffbffff000000000,0x7801c3efc0079e000001e7bfc0,0x7c01fc383c38000000f1e7bfc0,0x7381fc383cc0000000f1e7bfc0,0xe0fff80000000001f1f3effc00,0x8604c03000a3d7047b80fc1df8,0x184c0c03000bc50e7887c039df8,0x18438c03000a3d7047b881c1df8,0x5404e03000b841e700f1e7bfc0,0x6404e03000b841e700f1e7bfc0,0x7004e03000f801e700f1e7bfc0,0x8c04983000bc50f1807f039df8,0x881cb03000f841f300c1e7bfc0,0x84c4983000bc50f1887c039df8,0x8704e03000ec44e58270e3e1f8,0x9604e03000dc48e38470fc1df8,0x18818b03000f841f300c1e7bfc0,0x184c0983000bc50f1887c039df8,0x5804cc30007841ec00f1e7bfc0,0x6804cc30007841ec00f1e7bfc0,0x86048e3000dc48f80470fc1df8,0x84c481f000c3cf18078c039df8,0x8704963000ec44f80270e3e1f8,0x8e048e30007c60ec0380e39df8,0x9c04c63000bc50e6007f039df8,0x981ccc3000f841ec00c1e7bfc0,0x94c4c63000bc50e6087c039df8,0x6404bc3000b841f000f1e7bfc0,0x94c49e3000bc50f0087c039df8,0x943c91f000a3d7100b881c1df8,0x8b84f0300069e5813035860f1e,0x1e00031cce1e0780070771c1df8,0x1e00031cce183e0ec0c071c1df8,0x1300e03800ac14e0727b03e1f8,0x2a00e038009c10e470771c1df8,0x18218e03800b811e0f0fe063fc0,0x181c0e03800ac14e2727b1381f8,0xb85302c0216026d3835860f1e,0x2a05302c021c00ec78771c1df8,0x2e05302c021c00ec70771c1df8,0x6a05302c001c00ec78771c1df8,0x901d0c23030620730cc679b31e,0x88650c23030620733c0679b31e,0xb8504ec0216180d3835860f1e,0x2c05262c02038c0f8780e39df8,0x28c5262c02038c0f8e00e39df8,0x2e0510ec02460607333666331e,0x3c05862602038c00778f039df8,0x4c05262c02038c0f8780e39df8,0x48c5262c02038c0f8e00e39df8,0x4b050e2c0203980f8980e39df8,0x5c05862602038c00778f039df8,0xb01d40e3030606130cc679b31e,0xb05302c006c63027074e3e1f8,0xac50c2c00787800f071e3bdc0,0x2b05302c006c43027074e3e1f8,0x6805c02301181e00f0f1e7bfc0,0x61850c2c00607800f0f1e7bfc0,0x6a05302c00584600f0f1e7bfc0,0x93050626003c3c198070e39df8,0x14c46638003c30f0760c039df8,0x50c58626023000e071f3effc00,0x1f0007801e03c03e1f1f3e39c00,0x96046320c306387033061e0cde,0x9584782033c00e64313066331e,0x94c46621830c30f0760c039df8,0x7049626022c44f80270e3e1f8,0x5c49626022c44f80270f381f8,0x47049626020c44f80270e3e1f8,0x4e04cc23021841ec00f1e7bfc0,0x5804cc23021841ec00f1e7bfc0,0x5184cc23028041ec00f1e7bfc0,0x54049c26023841f000f1e7bfc0,0x5c049c26023841e000f1e7bfc0,0xa8048e23021c40ec0f80e39df8,0x128048e23021c40ec0f80e39df8,0x126048e26021c40f80470fc1df8,0x1301c028626004e07d84e3e1f8,0x14184300c3d87fe000001e7bfc0,0x561862982c000e071f26fcc00,0x1581982832c00260373866331e,0x1430460181f03830181f3effc00,0x2c14c28c26001f0fc01e3bdc0,0x3c14628626004f27c04e381f8,0x12c14c28c26001f07c01e3bdc0,0x34014628623000f0760f039df8,0xa8014c28c26001f0fc01e7bfc0,0x186020e0ce183ff000000e39df8,0x2581983030f02018c130698f1e,0x2581983600360198c130698f1e,0x18c001e1983f003018070e39df8,0x53018636000c0c180070e39df8,0x981703c0029826ac0c2760f1e,0x2981703c0029806ac0c2760f1e,0x1e00041c31d1c1f0c7f80001df8,0x3301703c002380e98380ec1df8,0xe002ce0ce0039f0c0c00e39df8,0x3879c3dfc3f800000001e7bfc0,0xa803c028000781ef0f01e7bfc0,0x1819bc03c000781ef0f01e7b300,0xf06260d823060e98180e39df8,0x4cc68607823030f87000039df8,0x4e0601cf03001f038380e39df8,0x5e0601cf0200670070771c1df8,0xc86640c3c21859933c0061b31e,0x16038f03ce060180070771c1df8,0x219c0cfc00781800f0f1e7b300,0x2a043330c186418c3836180cde,0x2a840cf03181c06f0a01e7b300,0x2a8430f031e05003323610331e,0xaa84cc003c79946c3831863300,0x86640cfc000781ef0f0061b300,0x10cc3801660c380e7860c039df8,0xaa303130c198603f2b7940000,0x2a830c1c3181806c080671b31e,0x4a830c1c3046180f0a00618cde,0x9983c3303001806c0c01e7bfc0,0x8cc1e1e01f300301860c039df8,0x2161e03461300800707f038dd8,0x3181e03581060180313d898f1e,0x1a0c2180780c3b0ff8000039df8,0x4981e03431200c01303d898f1e,0x4d01e03461200c00707b039df8,0xb81f02f02098582c0c2618f1e,0x2a61cc2cc2219004303e60331e,0x33017827820383187183039df8,0x2f01d82d820383098180e39df8,0x11e0401f0e1e078038380e39df8,0xa0c178278203c0187183039df8,0xa8613c23c281c01c3301860cde,0xa1c1f02f020380038380e39df8,0xa601f02c020387038380e39df8,0x7e05f0201c1c07038070e39df8,0x198013c23c281c18c33c1860cde,0x190193c23c281c19c03c1860cde,0x1c00061d81c3c3319860c039df8,0x18018c3303198660c0c01e7bfc0,0x140c061f81c303319860c039df8,0x10198c3303d98660c0c01e7b300,0xc0c3e01e003000e0778f039df8,0x8cc3e038003c00e0760c039df8,0xb003e02600380e00f0f1e7bfc0,0xce0271d81c1c3f1f8000001df8,0x17826c1ec3060860343066331e,0x3982c30cf078198c0c00618cde,0x33c67818630c30180070e39df8,0xe3871c71c1f87e3f3871c0000,0x1e00003cc307878033331e7b300,0xc603f01c0003870070771c1df8,0xf8014cc0cc07818f0c01e7b300,0x3f81fcfc1f87e00f0f1e00000,0x1e00031cce01f87ec7c771c0000,0x1660401cce01f87ec7c771c0000,0xa198c3cc31f878000001e7b300,0xf81cc0dce5e0868c0c066001e,0x44a21c2703001a72c135060e1e,0xc2a623040f0009fb04c8703ec0,0x30a21c24730019123c0461b0de,0x32221c24730013123c0461b0de,0x422a1c244f001a72cc05840f1c,0x442a1c244f001a72cc05060f1c,0x4aa26325330009fb0038703ec0,0x42aa53250f000e78c30e60321c,0x8c1d10e0c1a1e608c0ce06331e,0x4a822c21b3000e78c23860031e,0x1c0c09807038008e98380ec1df8,0xc0ae08c703800a6ac2c276421c,0xc0e608c703800a6ac2c276401e,0x1c06008c703800a6ac2c276431e,0x11306070703800a68c2c2664c1e,0x30c02b2862c00c1e0070638dd8,0x1c0184c083260078f0cc0618cde,0x56601c862c00f1e0070638dd8,0x30a01b287260211c023461c0de,0x1248018e84e60207c02c586431e,0x4981982b82063010c032698f1e,0x4a62a0e90e182873080e00331e,0x98c526201d4c40e6087c0ffc00,0x458055203f80078c3831940cc0,0x2a870303c181c06f0a0061b31e,0xa604f0003de661803036183fc0,0xa9843c080c79986cccc000331e,0x9987c0003c19866c0c01e7b300,0xae0730003d81c06cc0c6183fc0,0x55025420ce061e05cac061801e,0x1019cf0003c67f860c0c6183300,0x530154c0e985800c0c1252680,0xb40154c0e985800c041e11e80,0xd08550c3281d80300039408de,0x2a85302c001e0583323671801e,0x29850320c1e05803c0c0618cde,0x1c201280e030c2806007b039df8,0x14c0950c330187820334f58000,0x607bc30f306018003036183fc0,0x33015580ce1a18f0301842680,0x1150854f0321918000f6181680,0x2a0700030d86460c3831863fc0,0x607b3c3cc000000c3c31863fc0,0x10a870003c181e18f0a0061b31e,0xa860c130181e18f0a0061b31e,0xa1e00d30186660c3801863fc0,0xaa60310c1e01863323794001e,0x2a860c130181c18f0a0061b31e,0x680600d031185800f0f679b300,0x618600d03060600c3c31863fc0,0x3a03c00b306601e30b0061bfc0,0x5283c0083c0786680cc671b300,0x4660f30c3d987e00000061bfc0,0x29b80c8f01e260c0cc670001e,0x5a0380c8f01e21880b01e78cc0,0x1a82f008f01e666000c671801e,0x1a62c30bc07878600301800cde,0x5282c30b0c41e6600c0610331e,0x1560503210c980e6334f1e03300,0x186604ce40e7821ecfc00003300,0x18818331832c6087b0400783fc0,0x11e040f070f66266330c618001e,0x107c301ff001c0703f3f0e38000,0x4c6463210e1809e3f436780000,0x180a030cc0ca7d664cb01983200,0xc3981ca7eb39316018c0c6000,0x703d8e071cfc381c0000001df8,0x1c0510150c26060053ac2760f0c,0x60560150c06060053ac2760f0c,0x60c309708c6060053ac276411c,0x1a85140a82706000c83181cf1e,0x14c08b10b24c6004087c038dd8,0xc2088c50b24c6004887c030998,0x4160a512b24860048a3811c0de,0x17000543c0019998f0a0061b31e,0x1948058308061e1843831863fc0,0x18180b0e330199e63cfc000001e,0x114835030c041c18233359e001e,0x2b803cccf01f81ec3831860000,0x114845030307860660b0061b31e,0x222c543800199100f0f6713300,0x1158403f0c061e1843b319e0000,0x15805c00fc79e7843831860000,0x250851515207e003c8239408c0,0x2b80bc61f039316018c044000,0x9209054650b878012035060e1c,0xa18481442b0520b30c02760f0c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_14_0 : ∀ p ∈ mp da_14_0 ++ (mp da_14_1 ++ (mp da_14_2 ++ (mp da_14_3 ++ (mp da_14_4 ++ (mp da_14_5 ++ (mp da_14_6 ++ (mp da_14_7))))))), St 0 1 [(10, 2286572151)] 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_14_1 : ∀ p ∈ mp da_14_8 ++ (mp da_14_9 ++ (mp da_14_10 ++ (mp da_14_11 ++ (mp da_14_12 ++ (mp da_14_13 ++ (mp da_14_14 ++ (mp da_14_15))))))), St 0 1 [(10, 2286572151)] 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_9 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_10 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_11 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_12 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_13 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_14 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_15 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_14 : (mp da_14_0 ++ (mp da_14_1 ++ (mp da_14_2 ++ (mp da_14_3 ++ (mp da_14_4 ++ (mp da_14_5 ++ (mp da_14_6 ++ (mp da_14_7)))))))) ++ ((mp da_14_8 ++ (mp da_14_9 ++ (mp da_14_10 ++ (mp da_14_11 ++ (mp da_14_12 ++ (mp da_14_13 ++ (mp da_14_14 ++ (mp da_14_15))))))))) = La_14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_15 : Cov 0 0 [(10, 2286572151)] 15 La_15 :=
  step (W := 1) (by decide) (by decide) ca_14 (ea_14 ▸ (st_append ga_14_0 ga_14_1))

private theorem goal : CovQ 2286572151 15 TB := covQ.mpr ca_15

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1.H3 := goal

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1.H3 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H3.leaf
