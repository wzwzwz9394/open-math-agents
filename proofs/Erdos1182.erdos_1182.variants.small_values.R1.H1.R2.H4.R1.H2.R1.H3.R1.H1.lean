import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Rooted exhaustive search for sparse patterns, with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1_H1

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

/-- For every edge of the base, a pattern of `F` fits into the base without that edge. -/
private noncomputable def sub (b B : ℕ) (F : List (ℕ × ℕ)) (D : List ℕ) : Bool :=
  allB (fun i => allB (fun j => cond (edgeBit B i j)
    (fc (g0 D (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) (fun t =>
      and (Nat.ble (Nat.succ (Nat.mod t 32)) F.length) (and (okF b (Nat.div t 32) (F.getD (Nat.mod t 32) (0, 0)).1)
        (allB (fun u => allB (fun v => or (edgeBit (F.getD (Nat.mod t 32) (0, 0)).2 u v)
          (or (not (edgeBit B (nib (Nat.div t 32) u) (nib (Nat.div t 32) v)))
            (or (and (Nat.beq (nib (Nat.div t 32) u) i) (Nat.beq (nib (Nat.div t 32) v) j))
              (and (Nat.beq (nib (Nat.div t 32) u) j) (Nat.beq (nib (Nat.div t 32) v) i))))) u)
          (F.getD (Nat.mod t 32) (0, 0)).1)))) true) i) (Nat.succ b)

/-- A completed rooted search excludes the base pattern. -/
private theorem elim {b B : ℕ} {F : List (ℕ × ℕ)} {D : List ℕ} (hb : b + 1 ≤ 21) (cov : Cov (b + 1) B F 21 [])
    (hs : sub b B F D = true) (C : SimpleGraph (Fin 21))
    (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False) (av : ∀ c ∈ F, ¬ Fit c C) :
    ¬ Fit (b + 1, B) C := by
  classical
  have none : ∀ H : SimpleGraph (Fin 21), ¬ Gd (b + 1) B F H := fun H hH => by
    obtain ⟨P, _, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin 21) | Gd (b + 1) B F D}).exists_le_maximal hH
    obtain ⟨p, hp, _⟩ := cov P hP
    simp at hp
  rintro ⟨f, hf⟩
  change Fin (b + 1) ↪ Fin 21 at f
  by_cases all : ∀ i j : Fin (b + 1), edgeBit B i.val j.val = true → C.Adj (f i) (f j)
  · let e1 : {x : Fin 21 // x.val < b + 1} ≃ Fin (b + 1) :=
      ⟨fun x => ⟨x.1.val, x.2⟩, fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hb⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
    let e : {x : Fin 21 // x.val < b + 1} ≃ {x : Fin 21 // x ∈ Set.range f} :=
      e1.trans (Equiv.ofInjective f f.injective)
    let σ : Equiv.Perm (Fin 21) := e.extendSubtype
    have hσ : ∀ (x : Fin 21) (hx : x.val < b + 1), σ x = f ⟨x.val, hx⟩ := fun x hx =>
      e.extendSubtype_apply_of_mem x hx
    refine none (C.comap σ) ⟨fun x y z a c d => ht _ _ _ a c d, ?_, ?_⟩
    · rintro c hc ⟨g, hg⟩
      exact av c hc ⟨g.trans σ.toEmbedding, fun i j ne hb a => hg i j ne hb a⟩
    · intro x y hx hy
      rw [SimpleGraph.comap_adj, hσ x hx, hσ y hy]
      constructor
      · intro a
        by_contra hh
        rw [Bool.not_eq_true] at hh
        exact hf ⟨x.val, hx⟩ ⟨y.val, hy⟩ (fun h => a.ne (congrArg f h)) hh a
      · exact all ⟨x.val, hx⟩ ⟨y.val, hy⟩
  · push Not at all
    obtain ⟨i0, j0, hB, hC⟩ := all
    have main : ∀ i j : Fin (b + 1), j.val < i.val → edgeBit B i.val j.val = true → ¬ C.Adj (f i) (f j) → False := by
      intro i j lt hB hC
      have h1 := allB_spec (allB_spec hs i.val i.isLt) j.val lt
      rw [hB, cond_true, fc_eq] at h1
      generalize g0 D _ = t at h1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨hx, hw, hp⟩ := h1
      have hx' : Nat.mod t 32 < F.length := Nat.le_of_ble_eq_true hx
      have mem : F.getD (Nat.mod t 32) (0, 0) ∈ F := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
        exact List.getElem_mem hx'
      generalize F.getD (Nat.mod t 32) (0, 0) = c at *
      generalize Nat.div t 32 = w at *
      obtain ⟨g, gg⟩ := okF_spec hw
      have key : ∀ u v : Fin c.1, v.val < u.val → edgeBit c.2 u.val v.val = false → ¬ C.Adj (f (g u)) (f (g v)) := by
        intro u v lt hq a
        have h2 := allB_spec (allB_spec hp u.val u.isLt) v.val lt
        rw [hq, ← gg u, ← gg v] at h2
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · exact Bool.noConfusion h2
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · rw [Bool.not_eq_true'] at h2
          refine hf (g u) (g v) (fun h => a.ne (congrArg f h)) h2 a
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · rw [Bool.and_eq_true] at h2
          rw [Fin.ext (Nat.eq_of_beq_eq_true h2.1), Fin.ext (Nat.eq_of_beq_eq_true h2.2)] at a
          exact hC a
        · rw [Bool.and_eq_true] at h2
          rw [Fin.ext (Nat.eq_of_beq_eq_true h2.1), Fin.ext (Nat.eq_of_beq_eq_true h2.2)] at a
          exact hC a.symm
      refine av c mem ⟨g.trans f, fun u v ne hq a => ?_⟩
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact key v u lt (by rw [edgeBit_symm]; exact hq) a.symm
      · exact key u v lt hq a
    rcases lt_trichotomy i0.val j0.val with lt | e | lt
    · exact main j0 i0 lt (by rw [edgeBit_symm]; exact hB) (fun a => hC a.symm)
    · rw [e, edgeBit_self] at hB
      exact Bool.noConfusion hB
    · exact main i0 j0 lt hB hC

private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private def Fa : List (ℕ × ℕ) := [(11, 0x100a095042ad), (10, 0)]

set_option maxRecDepth 9999 in
private def da_9_0 : Ds := [
(0,[],[1,5,9,13,17,21,25,29,33],[0x4a0e629062080000001ff])]

set_option maxRecDepth 9999 in
private def da_10_0 : Ds := [
(0x1ff000000000,[0x25073148310401,0x29073148310401],[1,30,26,22,18,14,10,6,2,33],[0xa4a0e629062080000001ff,0xa49cc520c4102000200201,0xa498a41882041c00400203,0xa494831040839800600207,0xa49062081073140080020f,0x9520e6290620800080021f,0x9520e6290620800060023f,0x9520e6290620800040027f,0x9520e629062080002002ff])]

set_option maxRecDepth 9999 in
private def da_11_0 : Ds := [
(0x3ffff000000000,[0x20468100ea324a0,0x2d073148310401],[38,2,6,10,14,18,22,26,30,33,5291],[0x16a4a0e629062080000001ff,0x16a49cc520c4102000200201,0x16a498a41882041c00400203,0x16a494831040839800600207,0x16a490620810731400a0020f,0x12a5a0e62906208000a0021f,0x12a5a0e6290620800060023f,0x12a5a0e6290620800040027f,0x12a5a0e629062080002002ff,0x16a49cc520c4102000800601,0x16a498a41882041c00c00603,0x16a494831040839800e00607,0x16a49062081073140100060f]),
(0x600ff000000000,[0xce208149290c1,0x308ea180a45a020],[299,1,936,26,22,29,18,14,10,6,2,33,1191],[0x14b4a0e629062080008004ff]),
(0x7007f000000000,[0x140910544320e1,0x880b218a71a140],[427,1,808,22,18,25,14,10,6,2,33,30,1063,1060],[0x14b4a0e62906208000c0047f]),
(0x7803f000000000,[0x140910544320e1,0x18826280ea22d00],[555,1,680,18,14,21,10,6,2,33,30,26,935,1060],[0x14b4a0e62906208000e0043f]),
(0x7c01f000000000,[0x140910544320e1,0x20468100eb328a0],[683,1,30,26,22,1060,33,1172,552,14,10,17,6,40],[0x14b4a0e6290620800100041f])]

set_option maxRecDepth 9999 in
private def da_12_0 : Ds := [
(0xffbffff000000000,[0x20468100ea324a0,0x31073148310401],[42,38,2,6,10,14,18,22,26,30,33,45,5295],[0x316a4a0e629062080000001ff,0x314959cc520c4102000200201,0x3149598a41882041c00400203,0x3149594831040839800600207,0x314959062081073140080020f,0x2d49620e6290620800080021f,0x2d49620e6290620800060023f,0x2d49620e6290620800040027f,0x2d49620e629062080002002ff,0x316a49cc520c4102000a00601,0x316a498a41882041c00c00603,0x316a494831040839800e00607,0x316a49062081073140100060f,0x316a49cc520c4102001400e01,0x316a498a41882041c01600e03,0x316a494831040839801800e07,0x316a490620810731401a00e0f]),
(0x1803feff000000000,[0x314eb20c4c0a000,0x22d0a38c4609400,0x2886c018e820560],[303,2,6,10,14,18,22,26,940,29,1184,1448,1316],[0x298b4a0e62906208000a008ff,0x316a4a0e62906208001200c0f]),
(0x1c03fe7f000000000,[0x2040c2984859c60,0x25073148310401,0x314eb20c4c0a000,0x20d0a3ac4609400],[431,2,6,10,14,18,22,812,25,1184,1180],[0x298b4a0e62906208000c0087f,0x316a4a0e62906208001c00c0f]),
(0x1e03fe3f000000000,[0x29068104ec32c00,0x290eb30c4c0a000,0x20468100eb328a0,0x190cc42ce128040],[559,2,6,10,14,18,684,21,30,26,1176,1408,1060,5291],[0x298b4a0e62906208000e0083f,0x316a498a441c6208001e00c0f]),
(0x3801feff000000000,[0x284e4188cc02d00,0x24a12290b008c1],[303,38,1060,1312,29,26,940,22,18,14,33,10,6,2],[0x2d8a4a0e629062080014008ff]),
(0x1f03fe1f000000000,[0x20468100ec32ca0,0x20ccb2b00811c20,0x25073148310401,0x31073148310401,0x20c070b0a242cc0],[687,2,6,10,14,556,17,30,26,22,1172,1408,1060,45,8871],[0x316a4948341cc208002000427,0x316a4a0e62882020c02200463,0x316a4a0c520c4101c024004e1,0x298b4a0e6290620800100081f,0x2d8950c4101cc522001200c01,0x2d8950c41018a441c01c00c03,0x2d8950c41020e629001e00c07,0x316a49cc52206208002600c0f]),
(0x3c00fe7f000000000,[0x24a12290b008c1,0x980428ceb43040],[431,38,1060,1312,25,22,812,18,29,14,10,6,2,33,1180],[0x2d8a4a0e6290620800160087f]),
(0x3e007e3f000000000,[0x8066110eb430a0,0x24a12290b008c1],[559,38,1060,1312,33,30,26,1304,21,18,684,14,10,6,2],[0x2d8a4a0e6290620800180083f]),
(0x3f003e1f000000000,[0x20468100ec32ca0,0x24a12290b008c1],[687,38,30,26,22,1060,33,1300,17,14,556,10,6,2],[0x2d8a4a0e62906208001a0081f])]

set_option maxRecDepth 9999 in
private def da_13_0 : Ds := [
(0x7fcffbffff000000000,[0x20468100ea324a0,0x35073148310401],[46,42,38,2,6,10,14,18,22,26,30,33,49,5299],[0x6b16a4a0e629062080000001ff,0x6ad4961cc520c4102000200201,0x6ad49618a41882041c00400203,0x6ad49614831040839800600207,0x6ad4961062081073140080020f,0x62d496a0e6290620800080021f,0x62d496a0e6290620800060023f,0x62d496a0e6290620800040027f,0x62d496a0e629062080002002ff,0x6a92c59cc520c4102000a00601,0x6b16a498a41882041c00c00603,0x6b16a494831040839800e00607,0x6b16a49062081073140100060f,0x6b16a49cc520c4102001400e01,0x6b16a498a41882041c01600e03,0x6b16a494831040839801800e07,0x6b16a490620810731401a00e0f,0x6b16a49cc520c4102001c01e01,0x6b16a498a41882041c01e01e03,0x6b16a494831040839802001e07,0x6b16a490620810731402201e0f]),
(0x24007fbffff000000000,[0x314ec20c4d0a000,0x2310938c4609400,0x60467100ca2a480,0x39482184c0621a0],[307,38,1328,1068,26,22,18,14,10,6,2,1440,944,29,1572],[0x6356a4a0e62906208000a010ff,0x6b16a4a0e6290620800120120f]),
(0x26003fbffff000000000,[0x290613080d430e0,0x314ec20c4d0a000,0x20d093b04609400,0x10587180ca2a480],[435,38,30,1068,1436,1328,22,18,14,10,6,2,25,816],[0x5352c5a0e62906208000c0107f,0x6b16a4a0e6290620800240120f]),
(0x27001fbffff000000000,[0x288cd3b10018480,0x290ec30c4d0a000,0x20468100ec324a0,0x190a8080ed33040],[563,38,30,26,1432,1068,18,14,10,6,2,688,1572,21,5291],[0x5352c5a0e62906208000e0103f,0x6b16a498a441c620800260120f,0x6b16a498a441c620800280160f]),
(0x27800fbffff000000000,[0x20468100ed330a0,0x18828034ac390c0,0x35073148310401,0x20ccc2b40811c20,0x302638d0b208a1],[691,2,6,10,14,560,38,30,26,22,1428,1536,17,1068,49,8755,8879,5291],[0x6b16a4948341cc208002a00227,0x6b16a4a0e62882020c02e00263,0x6b16a4a0c520c4101c030002e1,0x5352c5a0e6290620800100101f,0x6352a58c4101cc522001201201,0x6352a58c41018a441c02401203,0x6352a58c41020e629002601207,0x6b16a49cc5220620800340120f,0x6356a48c4101cc522002c01601,0x6356a48c41018a441c03201603,0x6b16a48c41020e629003601607,0x6b16a49cc5220620800380160f]),
(0x1c00ff9feff000000000,[0x39482184c0621a0,0x2310b38c4609400,0x314ec20c4d0a000],[307,38,1060,1312,26,22,18,14,10,6,2,944,29,5295],[0x5b58a4a0e629062080014010ff,0x6b16a4a0e62906208002c0180f]),
(0x1e00ff8fe7f000000000,[0x20c482980c3b420,0x20d0b3b04609400,0x314ec20c4d0a000],[435,38,1060,1312,30,1308,22,18,14,10,6,2,816,25,5295],[0x5b58a4a0e6290620800160107f,0x6b16a4a0e6290620800320180f]),
(0x1f00ff87e3f000000000,[0x2142d0218611c60,0x290ec30c4d0a000,0x20468100ec32ca0,0x28467008cc43480],[563,38,1060,1312,30,26,1304,33,18,14,10,6,2,688,21,41,5295],[0x5b58a4a0e6290620800180103f,0x6356a498a441c620800360180f]),
(0x1f80ff83e1f000000000,[0x41cc42b40a1a440,0x188060b4a43b100,0x20468100ed330a0,0x25073148310401,0x2a08a1a5a2380c0,0x20ccc2b40811c20],[691,2,6,10,14,38,30,26,22,1060,1300,33,41,560,1536,49,17,8875],[0x6b16a4948341cc208003a00827,0x6b16a4a0c520c4101c03c008e1,0x6b16a49cc52206208003e00a0f,0x6b16a4948341cc208004000a27,0x6b16a4a0e62882020c04200a63,0x6b16a4a0c520c4101c04400ae1,0x5b58a4a0e62906208001a0101f,0x6356a48c41020e629002801807,0x6356a48c41020e62900380180f]),
(0x303d803e0ff000000000,[0x188e40142b434c0,0x2a1633104c09c00,0x2150031c2d13060],[303,26,22,18,940,1184,29,691,1072,8875,13,10,424,6,33,2,1060],[]),
(0x3c007f9feff000000000,[0x302638d0b208a1,0x21d862a1a008c40],[307,42,38,1060,1440,29,26,944,22,18,14,33,10,6,2,45],[0x6356a4a0e62906208001c010ff]),
(0x3e003f8fe7f000000000,[0x302638d0b208a1,0x11020194cd3b100],[435,42,38,1060,1440,25,22,816,33,18,14,30,10,6,2,45,1071],[0x6356a4a0e62906208001e0107f]),
(0x3f001f87e3f000000000,[0x302638d0b208a1,0x100871850d2b0c0],[563,42,38,1060,1440,33,30,26,1432,21,18,688,14,10,6,2,45],[0x6356a4a0e6290620800200103f]),
(0x3f800f83e1f000000000,[0x302638d0b208a1,0x20468100ed330a0],[691,42,38,30,26,22,1060,33,1428,17,14,560,10,6,45,2],[0x6356a4a0e6290620800220101f]),
(0x303dc03e07f000000000,[0x194c40880d3ad00,0x2a16321c4c09800,0x414e33104d0b000],[431,2,6,10,30,1060,1180,22,18,812,13,424,25,33,691,8875,1200,1556],[]),
(0x303d383e18f000000000,[0x3850010cad22cc0,0x395641984d0a000,0x302638d0b208a1,0x184ab20906034e0,0x2150031c2d13060],[559,2,6,10,30,1068,13,424,1280,691,22,18,25,804,1168,1564,33,1200,8875],[]),
(0x141d9c1f0c7000000000,[0x1c440986d42ca0,0x214e030c4c43420,0x18684894401421],[691,2,6,1280,296,9,300,1408,26,18,14,21,688,1164,1432,940,29,687,33,8755,1312],[0x4b58b520e629062080040018c0]),
(0x11e1f030e1f000000000,[0xa0453808c1b4c0,0x199672144d0a800,0x302638d0b208a1,0x20867080ab434c0],[691,2,6,30,22,14,304,1300,25,804,9,8751,17,33,8871,556,8755,1072,1292,1564,1536,1180],[0x4b58b520e62906208004201807]),
(0x13c1b821e8f000000000,[0x40467100cd2b080,0x38468100cd2ac80,0x18684894401421],[691,2,6,10,432,13,428,1408,22,18,25,807,29,804,1296,1168,8871,33,1536,1072,1568,687,1436],[0x4b58b520e6290620800440180f]),
(0x303d783e10f000000000,[0x808b2a14711860,0x41cc32900d0b040,0x40c05104ed22cc0,0x188ea32c8d0a000,0x90ca28d2811c00],[691,2,6,10,424,1280,13,26,22,18,932,29,687,1168,1568,1072,1324,8871,33,1068],[0x4b58b520e62906208003e01900])]

set_option maxRecDepth 9999 in
private def da_14_0 : Ds := [
(0x7fc7fcffbffff000000000,[0x20468100ea324a0,0x39073148310401],[50,46,42,38,2,6,10,14,18,22,26,30,33,53,5303],[0xe6b16a4a0e629062080000001ff,0xe62d4969cc520c4102000200201,0xe62d49698a41882041c00400203,0xe62d49694831040839800600207,0xe62d4969062081073140080020f,0xd62d49720e6290620800080021f,0xd62d49720e6290620800060023f,0xd62d49720e6290620800040027f,0xd62d49720e629062080002002ff,0xe5a92d61cc520c4102000a00601,0xe5a92d618a41882041c00c00603,0xe5a92d614831040839800e00607,0xe5a92d61062081073140100060f,0xe6b16a49cc520c4102001400e01,0xe6b16a498a41882041c01600e03,0xe6b16a494831040839801800e07,0xe6b16a490620810731401a00e0f,0xe6b16a49cc520c4102001c01e01,0xe6b16a498a41882041c01e01e03,0xe6b16a494831040839802001e07,0xe6b16a490620810731402201e0f,0xe6b16a49cc520c4102002403e01,0xe6b16a498a41882041c02603e03,0xe6b16a494831040839802803e07,0xe6b16a490620810731402a03e0f]),
(0x44003fcffbffff000000000,[0x314ed20c4e0a000,0x68467100ca2a480,0x2350938c4609400,0x381c8688c519020],[311,42,38,1460,1072,26,22,18,14,10,6,2,1700,29,948,1568],[0xd7316a4a0e62906208000a020ff,0xe6b1495a0e6290620800120220f]),
(0x46001fcffbffff000000000,[0x2904130c0e3b500,0x314ed20c4e0a000,0x20d093b44609400,0x105a7180ca2a480],[439,42,38,30,1072,1564,1460,22,18,14,10,6,2,820,25],[0xd7316a4a0e62906208000c0207f,0xe6b1495a0e62906208002c0220f]),
(0x47000fcffbffff000000000,[0x2140e0a1a711860,0x290ed30c4e0a000,0x20468100ed324a0,0x20c06104ee2b500],[567,42,38,30,26,1072,1560,18,14,10,6,2,692,1700,21,5295],[0xd7316a4a0e62906208000e0203f,0xe6b149598a441c6208002e0220f,0xe6b16a498a441c620800300260f,0xe6b16a498a441c6208003202e0f]),
(0x478007cffbffff000000000,[0x20ccd2b80811c20,0x20468100ee334a0,0x18826038a43b500,0x242669c6461541,0x39073148310401],[8759,2,6,10,14,564,30,26,22,1556,42,38,33,695,1664,1072,49,53,17,8883,5295,45],[0xe6b1495948341cc208003400227,0xe6b1495a0e62882020c03600263,0xe6b1495a0c520c4101c03a002e1,0xd7316a4a0e6290620800100201f,0xd72d4960c4101cc522001202201,0xd72d4960c41018a441c02c02203,0xd72d4960c41020e629002e02207,0xe6b14959cc52206208003e0220f,0xd72d8a48c4101cc522003802601,0xd72d8a48c41018a441c03c02603,0xe6b16a48c41020e629004002607,0xe6b16a49cc5220620800420260f,0xe6b16a49cc520c4102004402e01,0xe6b16a48c41018a441c04602e03,0xe6b16a48c41020e629004802e07,0xe6b16a49cc52206208004a02e0f]),
(0x64003fc7fbffff000000000,[0x314ed20c4e0a000,0x2350938c4609400,0x68467100ca2a480,0x381c8688c519020],[311,46,1068,1568,38,1332,2,6,10,14,18,22,26,948,49,29,12471],[0xb7292d620e629062080014020ff,0xe6a92c5a0e6290620800380220f]),
(0x1e007fcff8fe7f000000000,[0x118602910e3b420,0x314ed20c4e0a000,0x20d0b3b44609400,0x105a7180cc2ac80],[439,46,38,1060,1312,30,1308,1588,22,18,14,10,6,2,25,820],[0xb7358a4a0e6290620800160207f,0xe6b16a4a0e62906208003c0280f]),
(0x1f007fcff87e3f000000000,[0x110ee3350128060,0x290ed30c4e0a000,0x20468100ed32ca0,0x14881046e3b4c0],[567,46,38,1060,1312,30,26,1304,18,14,10,6,2,692,41,12727,21,5299],[0xb7358a4a0e6290620800180203f,0xd72d8a498a441c620800400280f,0xe6b16a498a441c6208004e0380f]),
(0x1f807fcff83e1f000000000,[0x415c0398491a880,0x185c5200c23b500,0x20468100ee334a0,0x3a08a1a5c2284c0,0x20ccd2b80811c20,0x242669c6461541],[695,2,6,10,14,46,38,30,26,22,1060,1300,33,41,1664,564,12855,53,5299,8875,17],[0xe6b16a4948341cc208004c00827,0xe6b16a4a0c520c4101c050008e1,0xe6b16a49cc52206208005200a0f,0xe6b16a4948341cc208005400a27,0xe6b16a4a0e62882020c05800a63,0xe6b16a4a0c520c4101c05a00ae1,0xe6b16a4948341cc208005c01827,0xe6b16a4a0c520c4101c060018e1,0xb7358a4a0e62906208001a0201f,0xd72d8a48c41020e629003002807,0xd72d8a48c41020e62900420280f,0xd7292c58c41020e629004e03807,0xe6b16a49cc5220620800660380f]),
(0x483e4007fbfff0000000000,[0x2a1833104d09c00,0x414e33104e0b400,0x3942e1988062040,0x10408638a3324e0,0x105093b1c401860,0x4184d191c1380a0],[307,26,22,18,944,1440,695,1680,29,948,6,10,2,1196,13],[0xe6b16a4a0a419cc208005601417,0xe6b16a4a0e62906208005e01433,0xe6b16a4a0e520c4101806201471,0xe6b16a4a0e629062080064014f0]),
(0x3c007fc7f9feff000000000,[0x314ed20c4e0a000,0x2350c38c4609400,0x381c8688c519020],[311,42,38,1060,1440,26,22,18,14,10,6,2,948,45,29,5299],[0xc7356a4a0e62906208001c020ff,0xd7316a4a062080e62900440300f]),
(0x3e007fc3f8fe7f000000000,[0x198ee434a110080,0x20d0c3b44609400,0x2142e00d02334e0],[439,42,38,1060,1440,30,1436,2,6,10,14,18,22,820,25,5299],[0xc7356a4a0e62906208001e0207f,0xd7316a4a0e6290620800460300f]),
(0x3f007fc1f87e3f000000000,[0x194ce3b50110080,0x290ed30c4e0a000,0x20468100ed330a0,0x8a8184ed33880],[567,42,38,1060,1440,30,26,33,1432,18,14,10,6,2,692,21,45,5299],[0xc7356a4a0e6290620800200203f,0xd7316a498a441c620800480300f]),
(0x3f807fc0f83e1f000000000,[0x400e33148a0a440,0x41ca23380b1a880,0x20468100ee334a0,0x399234144b0a800],[695,2,6,10,14,42,38,30,26,22,1060,1428,33,45,53,17,564,8879],[0xe6b16a4948341cc208006801027,0xe6b16a4a0c520c4101c06a010e1,0xe6b1495a0c520c4101c06c012e1,0xc7356a4a0e6290620800220201f,0xd7316a48c41020e629003203007,0xd7316a48c41020e629004a0300f]),
(0x7c003fc7f9feff000000000,[0x242669c6461541,0x29002384cd1b900],[311,46,42,38,1060,1568,29,26,948,22,18,33,14,10,6,49,2],[0xd7316a4a0e629062080024020ff]),
(0x7e001fc3f8fe7f000000000,[0x242669c6461541,0x1802d2888871cc0],[439,46,42,38,1060,1568,33,30,25,22,18,820,14,10,6,2,49,1180],[0xd7316a4a0e6290620800260207f]),
(0x7f000fc1f87e3f000000000,[0x242669c6461541,0x10a8184ee33440],[567,46,42,38,1060,1568,33,30,26,1560,21,18,692,14,10,6,49,2],[0xd7316a4a0e6290620800280203f]),
(0x7f8007c0f83e1f000000000,[0x242669c6461541,0x20468100ee334a0],[695,46,42,38,1060,1568,33,30,26,1560,22,17,14,10,564,6,2,49,1172],[0xd7316a4a0e62906208002a0201f]),
(0x483e6003fbfff0000000000,[0x304601150c238e0,0x118201a1872b880,0x414e33104e0b400,0x2a18321c4d09800,0x105093b1c401860,0x4184d191c1380a0],[435,30,1068,1436,22,18,816,10,6,2,420,1680,1152,13,695,1460],[0xe6b16a498a41a0e208006e01417,0xe6b16a49cc82906208007001433,0xe6b16a49cc520c4102007201471]),
(0x483e1c0c7bfff0000000000,[0x388ae230c040460,0x184cc288e403900,0x1040640cae230e0,0x414c03904e0b460,0x11584098e303900,0x188ac220ee09800,0x3465208e05a0c1],[563,30,1072,1432,18,10,6,2,1424,22,420,812,25,1692,1152,13,1196,1460,695],[0xe6b16a4a0e520cc208007401487,0xe6b16a4a0e2080c520c07601583]),
(0x583e1c0c7be1f0000000000,[0x388201a0cc238a0,0x414e33104e0b400,0x188c92b08809c00,0x880770ca9228c0],[563,38,30,1072,1432,18,10,6,2,420,13,1324,1280,1692,21,1424,22,1564,820,33,695],[]),
(0xc1e4e063bfef8000000000,[0x98453806e43080,0x20ca031c4e43420,0x389a03048e1b0a0,0x25073148310401,0x88c299c838c20,0x398a12306d03840,0x20ce83380d11420,0x8c83b861230a0,0x3888c1b8c809400,0x3942d038c820860,0x39073148310401,0x19dc82184d09400,0x99c8100ac21c60,0x3880433861430a0],[8759,691,26,18,14,692,6,2,1152,1420,304,21,9,1560,1536,49,1440,1688,948,53,1588,1676,29,8755,695],[0xe6b16a4a0a438c460800780041b,0xe6b16a4a0e6188a408007a0044b,0xe6352a5a0e62040311407a00459,0xe6b16a4a0a4188e101807c004c9,0xe6b16a4a0e61040520c08400543,0xd7316951c861890101408000549,0xe6352a5a0e62906208008400558,0xd6394959c83104062a007e005c1,0xd7316951c833150208007e005c8,0x96b96c520e61040520c054030c0,0xc6b94b498e82906208006203440,0xc6b94b4a0e629062080072034c0]),
(0x603dc00f81feff000000000,[0x2a1833104d09c00,0x414e33104e0b400,0x308ae184e801180],[307,38,1060,1312,26,22,18,944,29,948,1680,815,33,13,695],[]),
(0x9e27800fbff87000000000,[0x204409ccd2b860,0x82720cae430c0,0x219871944e0a400,0x399a34144e0ac00,0x88871b4ac43800,0x1218509c8e1b400,0x3465208e05a0c1,0x4cc2b48871c40,0x39073148310401,0x4046d2b8e401840,0x8866238e02b100,0x81c710cc42b100,0x10c26038ac410e0],[8759,691,30,22,14,6,2,308,1172,812,1436,25,1536,9,1428,1164,1664,1076,1692,53,49,560,1548],[0xe6b16a498a83906208007e00427,0xe6b16a48c48398a40800800042b,0xe6b16a49cc520c4808008200463,0xc7352b51101018a718807a0048b,0xd7316951d031040521807800499,0xc7352b5190538404188080004a3,0xe6b16a4a0e629061008086004a9,0xe6b16a4a0e629062080088004b8,0xe6b16a4a0e4198a208008a004e8,0xd639495840311d0521807800589,0xe6b16a4a0e62906208008c00598,0xd63949590672a0c2080088005a8,0x97354c5a0e62906208005803007,0xc6b94b4948100c4732005e03401,0xc6b94b4948100c4839807003403,0xc7352b518a41a0e208007603407]),
(0xbc25c047bff0f000000000,[0x38468100ce2b080,0x188cc2b4ee0a000,0x184043b9022b0c0,0x40467100ce2b480,0x10cad3310e09c00,0x3465208e05a0c1,0x88d3b90519820,0x10c260388c3b500,0x39073148310401,0x105c7180cd2b080],[8759,691,22,18,804,1168,10,6,2,432,1424,25,1536,13,1664,1180,1440,49,1564,1076,944,53,695,8755],[0xc6b94b498a41a0e208008400417,0xe6b16a4a0e520c4101808e00471,0xd73169520a720c4101808a004b1,0xd639495950720c4101808a00531,0xc6b94b49cc41944102008800591,0xe6b16a4a0e629062080090005b0,0x97354c5a0e62906208005a0300f,0xc6b94b49cc2080a41a005603401,0xc6b94b4a0e20808331406e03403,0xc6b94b49cc20810520c07403407,0xe6b16a4a0e6290620800940340f]),
(0x603de00f80fe7f000000000,[0x114682180c0b8e0,0x2a18321c4d09800,0x414e33104e0b400],[435,38,1060,1312,30,1308,22,18,816,25,820,33,1680,8879,10,6,2,13,428,695],[]),
(0x483e3c087bfff0000000000,[0x1040640cae230e0,0x21c4d1ad00284c0,0x29c824380d19820,0x414e33104e0b400,0x1048c2a12701860,0x88ec321c501060,0x1882803889330e0,0x39073148310401,0x3940d0b903208c0,0x394c82382d12c60,0x188270388c324a0,0x398a32380d12c20],[695,2,6,10,420,1152,26,22,18,940,13,1424,1568,691,29,49,1444,1072,1076,8871,53],[0xe6b16a4a0a419cc208009200417,0xe6352a5a0c2080a419c09200471,0xe6b16a4a0a419cc208009600617,0xe6352a5a0c2080a419c09600c71,0xc6b94b4a062080e629009401507,0xc7352b520e62906208009402570,0x96b96c52062080e629005203100,0xc6b94b4a0e62906208006403500]),
(0x59c203cf831f8f000000000,[0x388201a0ce234a0,0x395a41984e0a000,0x242669c6461541,0x1048d3010e194e0,0x414c03904e0b060],[567,38,804,1304,30,22,18,1296,25,1072,1564,10,6,2,8879,13,428,33,1076,1408,691,9003],[]),
(0x583e3c087be1f0000000000,[0x188e93308e0a000,0x1040640cae230e0,0x414e33104e0b400,0x189c4080a9328e0,0x80cc2212711460,0x31c0e0b46442ca0],[695,2,6,10,424,1280,13,38,26,22,18,940,1568,29,420,12851,1424,41,1072,1460,691,8875],[]),
(0x241dce07c18ec7000000000,[0x19ca22180d43820,0x242669c6461541,0x21461438e902840,0x3082401cac1b900],[8759,691,26,18,14,692,21,1292,680,33,6,2,1408,300,9,676,38,29,944,1676,1688,1440,695,41,1064,12851],[0x97314b69cc82906208009602278])]

set_option maxRecDepth 9999 in
private def da_14_1 : Ds := [
(0x23c1dc08791e8f000000000,[0x465124e833480,0x40467100ce2b480,0x88ad2310703860],[8759,691,22,18,812,1424,25,808,1296,10,6,2,13,436,804,33,38,29,1436,1312,1664,695,41],[0xb7358a4a0e62906208006c0300f]),
(0x283dbc0f821f00000000000,[0x30cae21c204a040,0x3902b600ad30920,0x40467100ce2b080,0x414e33104e0b400],[295,26,22,18,932,691,29,948,1680,1456,10,6,2,420,13,432,1536,1696],[]),
(0x2c1dce07c18ec0000000000,[0x808b2992311d00,0x39860230ae0b440,0x208ee324a818020,0x398450342e23060],[423,26,18,14,676,691,21,692,1676,1456,6,2,304,9,292,33,29,948,1536],[]),
(0x29e1f80c383e07000000000,[0x3a06a20122284c0,0x200251890e3b0c0,0x391c030c28124a0,0x3114148cae42ce0,0x218509c8e1b440],[551,30,1060,691,33,22,812,1692,1456,25,1064,1300,548,14,17,9,6,2,1076,1548,1332,308],[]),
(0x2bc1dc08791e0f000000000,[0x40467100ce2b480,0x398491a1c1200a0,0x3150722c4a0a400,0x2190b29d4370520,0x2184e024682a8e0,0x3146b0a40e3a080,0x38468100ce2b080],[695,2,6,10,22,18,812,1424,25,808,1296,691,13,1060,33,1312,940,1180,29,12855,932,436,1436,37,944],[0xe6b16a4a0e520c4101809800c71])]

set_option maxRecDepth 9999 in
private def da_15_0 : Ds := [
(0xff87fc7fcffbffff000000000,[0x20468100ea324a0,0x39ac5a92310401,0x3d073148310401],[54,50,46,42,38,2,6,10,14,18,22,26,30,33,57,5307],[0x1ee6b16a4a0e629062080000001ff,0x1ed62d4971cc520c4102000200201,0x1ed62d49718a41882041c00400203,0x1ed62d49714831040839800600207,0x1ed62d4971062081073140080020f,0x1cd62d497a0e6290620800080021f,0x1cd62d497a0e6290620800060023f,0x1cd62d497a0e6290620800040027f,0x1cd62d497a0e629062080002002ff,0x1ec5a92e69cc520c4102000a00601,0x1ec5a92e698a41882041c00c00603,0x1ec5a92e694831040839800e00607,0x1ec5a92e69062081073140100060f,0x1ee6b16a49cc520c4102001400e01,0x1ee6b16a498a41882041c01600e03,0x1ee6b16a494831040839801800e07,0x1ee6b16a490620810731401a00e0f,0x1ee6b16a49cc520c4102001c01e01,0x1ee6b16a498a41882041c01e01e03,0x1ee6b16a494831040839802001e07,0x1ee6b16a490620810731402201e0f,0x1ee6b16a49cc520c4102002403e01,0x1ee6b16a498a41882041c02603e03,0x1ee6b16a494831040839802803e07,0x1ee6b16a490620810731402a03e0f,0x1ee6b16a49cc520c4102002c07e01,0x1ee6b16a498a41882041c02e07e03,0x1ee6b16a494831040839803007e07]),
(0x108003fc7fcffbffff000000000,[0x314ee20c4f0a000,0x70467100ca2a480,0x2390938c4609400,0x198ef0148870820],[315,46,42,38,1592,1076,26,22,18,14,10,6,2,1828,29,952,1696],[0x1cf6b16a4a0e62906208000a040ff,0x1ee6ad49620e6290620800120420f]),
(0x10c001fc7fcffbffff000000000,[0x1110f3b861300a0,0x314ee20c4f0a000,0x105c7180ca2a480,0x20d093b84609400],[443,46,42,38,30,1076,1692,1592,22,18,14,10,6,2,824,25],[0x1cf6b16a4a0e62906208000c0407f,0x1ee6ad49620e6290620800320420f]),
(0x10e000fc7fcffbffff000000000,[0x10c262910f3b800,0x290ee30c4f0a000,0x20468100ee324a0,0x221c619c4f09400,0x7046c1016551120],[571,46,42,38,30,26,1076,1688,18,14,10,6,2,696,8635,21,5299],[0x1cf6b16a4a0e62906208000e0403f,0x1ee6ad49618a441c620800340420f,0x1ee6b16a498a441c620800360460f,0x1ee6b16a498a441c6208003804e0f]),
(0x10f0007c7fcffbffff000000000,[0x20cce2bc0811c20,0x20468100ef338a0,0x1882803cae390c0,0x39a42a86849c41,0x3d073148310401],[8763,30,26,22,1076,1684,14,10,6,2,46,42,38,1792,699,568,17,57,8887,5299,49],[0x1ee6ad496148341cc208003a00227,0x1ee6ad49620e62882020c03c00263,0x1ee6ad49620c520c4101c03e002e1,0x1cf6b16a4a0e6290620800100401f,0x1cf62d4968c4101cc522001204201,0x1cf62d4968c41018a441c03204203,0x1cf62d4968c41020e629003404207,0x1ee6ad4961cc5220620800440420f,0x1cf6a92c58c4101cc522004004601,0x1cf6a92c58c41018a441c04204603,0x1ee6b16a48c41020e629004604607,0x1ee6b16a49cc5220620800480460f,0x1ee6b16a49cc520c4102004a04e01,0x1ee6b16a48c41018a441c04c04e03,0x1ee6b16a48c41020e629004e04e07,0x1ee6b16a49cc52206208005004e0f,0x1ee6b16a49cc520c4102005205e01,0x1ee6b16a48c41018a441c05405e03,0x1ee6b16a48c41020e629005605e07,0x1ee6b16a49cc52206208005805e0f]),
(0x188003fc3fcffbffff000000000,[0x314ee20c4f0a000,0x2390938c4609400,0x3982519048781c0,0x70467100ca2a480],[315,50,1072,1696,42,38,1464,26,22,18,14,10,6,2,1828,29,952],[0x16f525cd620e629062080014040ff,0x1ee62d496a0e6290620800400420f]),
(0x18c001fc1fcffbffff000000000,[0x1110f3b861300a0,0x314ee20c4f0a000,0x20d093b84609400,0x105c7180ca2a480],[443,50,1072,1696,42,38,30,1692,1464,22,18,14,10,6,2,824,25],[0x16f525cd620e6290620800160407f,0x1ee62d496a0e6290620800420420f]),
(0x18e000fc0fcffbffff000000000,[0x2902f021c719840,0x290ee30c4f0a000,0x20468100ee324a0,0x10c262910f3b800],[571,50,1072,1696,42,38,30,26,1688,2,6,10,14,18,696,1828,21,5295],[0x16f525cd620e6290620800180403f,0x1cf5258b698a441c620800460420f,0x1ee62daa498a441c620800600460f,0x1ee6b16a498a441c6208006204e0f]),
(0x18f0007c07cffbffff000000000,[0x1102803ca33b8c0,0x41cc42bc0d1b040,0x20468100ef338a0,0x3984d03d8440ca0,0x20cce2bc0811c20,0x39a42a86849c41],[699,50,42,38,30,26,22,1072,1684,14,10,6,2,33,53,1792,568,12859,57,8887,5295,17],[0x1ee62d496948341cc208005a00227,0x1ee62d496a0c520c4101c05c002e1,0x1ee62daa4948341cc208005e00627,0x1ee62daa4a0c520c4101c064006e1,0x1ee6b14959cc5220620800660120f,0x1ee6b1495948341cc208006801227,0x1ee6b1495a0e62882020c06c01263,0x1ee6b1495a0c520c4101c06e012e1,0x16f525cd620e62906208001a0401f,0x1cf5258b68c41020e629003604207,0x1cf5258b68c41020e62900480420f,0x1cf525ac58c41020e629006004607,0x1ee62daa49cc5220620800760460f,0x1ee6b16a48c41020e629007804e07,0x1ee6b16a49cc52206208007a04e0f]),
(0x1407c4003fcf83ffff000000000,[0x2a1a33104e09c00,0x38c44304a803da0,0x98871804f2b500,0x414e33104f0b800,0x8cb23da71a020,0x29c0e0bc8230d00],[311,12859,699,1072,38,1332,26,22,18,10,6,2,13,1700,948,1568,45,1808],[0x1ee6b16a4a0a419cc208006a02217,0x1ee6b16a4a0e62906208007002233,0x1ee6b16a4a0e520c4101807202271,0x1ee6b16a4a0e629062080074022f0]),
(0x78007fc7fc7f9feff000000000,[0x198ef0148870820,0x2390c38c4609400,0x314ee20c4f0a000,0x70467100cd2b080],[315,50,1720,1068,1064,1440,1060,42,2,6,10,14,18,22,26,38,29,952],[0x18f7356a4a0e62906208001c040ff,0x1cf6356a4a062080e629004a0500f]),
(0x7c007fc7fc3f8fe7f000000000,[0x290c0188ee0bd00,0x20d0c3b84609400,0x2150e38c4f09800,0x105c7180cd2b080],[443,50,42,38,1060,1440,30,1436,22,18,14,10,6,2,824,25,5303],[0x18f7356a4a0e62906208001e0407f,0x1cf6356a4a0e62906208004c0500f]),
(0x7e007fc7fc1f87e3f000000000,[0x110ef3390028460,0x290ee30c4f0a000,0x20468100ee330a0,0x288271810e23cc0],[571,50,42,38,1060,1440,30,26,18,14,10,6,2,1432,696,45,16827,21,5303],[0x18f7356a4a0e6290620800200403f,0x1cf6356a498a441c6208004e0500f,0x1cf6b16a498a441c620800780700f]),
(0x7f007fc7fc0f83e1f000000000,[0x18e22a06a0a480,0x3a0a433c2a1ac40,0x20468100ef338a0,0x399234144b0a800],[699,50,2,6,10,14,42,38,30,26,22,1060,1428,33,45,57,568,8879,17],[0x1ee6b16a4948341cc208007c01027,0x1ee6b16a4a0c520c4101c07e010e1,0x1ee6b1495a0c520c4101c080012e1,0x1ee6b16a4948341cc208008203027,0x1ee6b16a4a0c520c4101c084030e1,0x1ee62d496a0c520c4101c086032e1,0x18f7356a4a0e6290620800220401f,0x1cf6356a48c41020e629003805007,0x1cf6356a48c41020e62900500500f,0x1cf6b16a48c41020e629006207007,0x1cf6b16a48c41020e629007a0700f]),
(0xf8007fc3fc7f9feff000000000,[0x314ee20c4f0a000,0x2390d38c4609400,0x39402191e1321c0],[315,46,42,38,1060,1568,26,22,18,14,10,6,2,49,952,29,5303],[0x1af7316a4a0e629062080024040ff,0x1cf6b16a4a062080e62900520600f]),
(0xfc007fc1fc3f8fe7f000000000,[0x1880f0988829dc0,0x20d0d3b84609400,0x314ee20c4f0a000],[443,46,42,38,1060,1568,30,22,18,14,10,6,2,1564,824,25,5303],[0x1af7316a4a0e6290620800260407f,0x1cf6b16a4a0e6290620800540600f]),
(0xfe007fc0fc1f87e3f000000000,[0x1880f0a1c621ca0,0x290ee30c4f0a000,0x20468100ee334a0,0x194470110f0b8c0],[571,46,42,38,1060,1568,30,26,33,1560,18,14,10,6,2,696,49,21,5303],[0x1af7316a4a0e6290620800280403f,0x1cf6b16a498a441c620800560600f]),
(0xff007fc07c0f83e1f000000000,[0x398032a04a22420,0x395e94198450d60,0x20468100ef338a0,0x395033242a12c00],[699,46,42,38,1060,1568,30,26,22,33,1300,14,10,6,2,49,568,8883,57,17],[0x1ee6b16a4a0c520c4101c088020e1,0x1ee6ad49620c520c4101c08a022e1,0x1af7316a4a0e62906208002a0401f,0x1cf6b16a48c41020e62900580600f]),
(0x1f8003fc3fc7f9feff000000000,[0x39a42a86849c41,0x288ce00c27221e0],[315,50,46,42,38,1060,1696,29,26,952,22,18,33,14,10,6,53,2],[0x1cf6b16a4a0e62906208002c040ff]),
(0x1fc001fc1fc3f8fe7f000000000,[0x39a42a86849c41,0x204a71880e33d00],[443,50,46,42,38,1060,1696,33,30,1,22,18,14,10,6,25,824,53,1079],[0x1cf6b16a4a0e62906208002e0407f]),
(0x1fe000fc0fc1f87e3f000000000,[0x39a42a86849c41,0x2902600cef43840],[571,50,46,42,38,1060,1696,33,30,26,1688,21,18,696,14,10,53,6,2],[0x1cf6b16a4a0e6290620800300403f]),
(0x1ff0007c07c0f83e1f000000000,[0x39a42a86849c41,0x3dac5a928398a1,0x20468100ef338a0],[699,50,46,42,38,1060,1696,33,30,26,22,1684,17,14,568,10,6,53,2],[]),
(0x1407c6001fcf83ffff000000000,[0x198ef434a009040,0x8c44321a72bc00,0x414e33104f0b800,0x2a1a321c4e09800,0x2a1af01c64104c0,0x8cb23da71a020],[439,38,30,1072,1564,1332,22,18,10,6,2,428,1408,1808,699,820,1592,13,12859],[0x1ee6b16a498a41a0e208008c02217,0x1ee6b16a49cc82906208008e02233,0x1ee6b16a49cc520c4102009002271]),
(0x1407c1c063cf83ffff000000000,[0x888f2b4c019d00,0x410c13946e03c40,0x10c8d3050503ce0,0x419a41142f38c00,0x180c72b4820ad00,0x184eb43da601440,0x2200e0bce3288c0,0x8e61a02f2b480],[567,38,30,1076,1560,18,10,6,2,1552,22,428,816,1408,1820,1456,13,12727,1592,699,57,49,12859],[0x1ee6b16a4a0e520cc208009202287,0x1ee6b16a4a0e2080c520c09402383]),
(0x1307c1c063cffbe1f0000000000,[0x415a4118030bce0,0x1202500c8f334e0,0x888d28ce603d00,0x38c450810d32480,0x104ea401e469460,0x414e33104f0b800,0x100e943da609460,0x10c060bcea2a480],[567,38,8875,30,1076,22,18,1552,10,6,2,420,1820,1328,13,1280,41,824,12727,699],[0x1ee6b16a4a0e520cc208009602887]),
(0x1707c1c063cf83e1f0000000000,[0x188c92b48809c00,0x414e33104f0b800,0x6840913d4859c60,0x184cd280e443c40],[567,42,38,8879,30,1076,22,18,1552,10,6,2,420,13,25,816,1692,33,45,1592,699,1408],[]),
(0x483c4e031c7c3ffff000000000,[0x31c440b90d2bc60,0x194e12180e13d00,0x104eb321a478c00,0x395a33104f0b800,0x9cad219e312000,0x2904c0b90679c60,0x302b308aa68c81,0x104ab2350779800,0x3888d1bcc809400,0x29c2e03cc818880,0x3d073148310401,0x8e533d011b480,0x99e8100ad21c60,0x3840533c6223500],[8763,8759,26,18,14,6,2,696,1408,38,308,1548,699,21,1816,1688,1440,57,952,53,9,1844,29,1328,695],[0x1ee6b16a4a0a438c4608009a0021b,0x1ee6b16a4a0e6188a408009e0024b,0x1ed72d8a4a0e62040311409e00259,0x1ee6b16a4a0a4188e10180a2002c9,0x1ee6b16a4a0e61040520c0a400343,0x1cf6b12a59c861890101409c00349,0x1ed72d8a4a0e6290620800a400358,0x1cd7a58a59c83104062a0098003c1,0x1cf6b12a59c8331502080098003c8,0x18f7356a4a0e629062080068060c0,0x1af72d2a618e81040520c07206240,0x1af72d2a620e61040520c090062c0,0x1ee6b16a4a0e6290620800ae06640,0x1ee6b16a4a0e6290620800b0066c0]),
(0x43c478007cc3bffff000000000,[0x200461850f3b4a0,0x888f1b8c03b500,0x219a71944f0ac00,0x121a509c8f1b800,0x8e443c612b8c0,0x88871b8af43400,0x419c33944f0b000,0x3d073148310401,0x1da81b88a12420,0x4008e31de309440,0x806523ced408c0,0x208060bcad40ce0,0x2046503ce2434c0],[8763,8759,30,22,14,6,2,312,1428,38,816,699,1564,25,1792,1420,45,1664,1556,1820,53,564,1676,9,57,1080,5291],[0x1ee6b16a498a83906208009800227,0x1ee6b16a48c48398a408009c0022b,0x1ee6b16a49cc520c480800a000263,0x1af72d2a61101018a718809e0028b,0x1cf6b12a59d031040521809a00299,0x1af72d2a619053840418809c002a3,0x1ee6b16a4a0e6290610080a6002a9,0x1ee6b16a4a0e6290620800a8002b8,0x1ee6b16a4a0e4198a20800aa002e8,0x1cd7a58a5840311d0521809a00389,0x1ee6b16a4a0e6290620800ac00398,0x1cd7a58a590672a0c20800a8003a8,0x18f7356a4a0e62906208006c06007,0x1af72d2a60c410148732007006201,0x1af72d2a60c410148839808e06203,0x1af72d2a618a41a0e208009406207,0x1ae7b16a4948100c473200b406601,0x1ee6b16a49cc520c480800b806603,0x1ee6b16a4a0e6290620800ba06607]),
(0x14079c007fcf81feff000000000,[0x2a1a33104e09c00,0x3846d3088803ca0,0x98871804f2b500,0x414e33104f0b800,0x1850b3b5e401840,0x28ced1188f0a000],[311,12859,699,1060,38,1312,13,10,6,2,26,22,948,41,18,45,1808],[0x1ee6b16a4a0a419cc20800b203017,0x1ee6b16a4a0e6290620800b403033,0x1ae7b16a498e520c410200ae03071,0x1ee6b16a4a0e6290620800b6030f0])]

set_option maxRecDepth 9999 in
private def da_15_1 : Ds := [
(0x47845c023c87bffff000000000,[0x40467100cf2b880,0x10cce2b50f09c00,0x10d0503ce1238c0,0x38468100cf2b480,0x188cd2b8ef0a000,0x104ae321e719000,0x188060bc8d438e0,0x15c81352458581,0x3d073148310401,0x105e7180ce2b480],[8763,8759,22,18,10,6,2,440,1424,38,816,25,1552,699,1792,1436,57,1568,1664,1708,1080,13,53,1332,695],[0x1ae7a56a618a41a0e20800a400217,0x1ee6b16a4a0e520c410180be00271,0x1cf6b12a5a0a720c410180aa002b1,0x1cd7a58a5950720c410180aa00331,0x1ae7a56a61cc4194410200a800391,0x1ee6b16a4a0e6290620800c2003b0,0x18f7356a4a0e62906208006e0600f,0x1ae7a56a61cc2080a41a006a06201,0x1ae7a56a620e20808331408c06203,0x1ae7a56a61cc20810520c09206207,0x1ee6b16a4a0e6290620800c80620f,0x1ae7b16a49cc2080a41a00b206601,0x1ae7b16a4a0e2080833140bc06603,0x1ee6b16a4a0e520cc20800ca06607,0x1ee6b16a4a0e6290620800cc0660f]),
(0x14079e007fcf80fe7f000000000,[0x3040f209a72a060,0x184ed3088803ca0,0x414e33104f0b800,0x2a1a321c4e09800,0x8eb435e619420,0x28ced1188f0a000],[439,38,1060,1312,30,1308,22,18,820,10,6,2,428,1808,1408,13,699,1336],[0x1ee6b16a498a41a0e20800bc03017,0x1ae7b16a48408398622900b803033,0x1ae7b16a49cc520c410200b003071]),
(0x1407c3c043cf83ffff000000000,[0x3a06e111e1280c0,0xccd3ad0511020,0x414e33104f0b800,0x10c080bcad3acc0,0x315e83904c0b860,0x188ad23d0709800,0x8907180cf2b480,0x3982e03d0328880,0x3984e0a18020ca0,0x1882603d0d2ace0,0x3d073148310401],[699,38,26,22,18,10,6,2,428,1408,944,1552,12855,29,1824,57,1456,53,49,1336,1076,13,695,41,1592,12859],[0x1ee6b16a4a0a419cc20800c000217,0x1ed72d8a4a0c2080a419c0c000271,0x1ee6b16a4a0a419cc20800c400617,0x1ed72d8a4a0c2080a419c0c400671,0x1ee6b16a4a0a419cc20800c600a17,0x1ed72d8a4a0c2080a419c0c601271,0x1ae7a56a62062080e62900c802307,0x1af72d2a620e6290620800c804370,0x18f7356a4a0e62906208006606100,0x1af72d2a62062080e629007406300,0x1ae7b16a4a0e6290620800b606700]),
(0x1338403c7c0ffb1f8f000000000,[0x4048f2b8c710060,0x2a0813986f03440,0x184ae308e443c00,0x415c4118030bce0,0x40c250088e3bcc0,0x39a42a86849c41,0x1010c3bdc609460,0x4180d0bce3208a0],[571,38,804,1304,30,22,18,1296,10,6,2,432,25,1692,1536,1080,1572,13,41,1332,695],[0x1af72d8a49902080e520c0ca04887,0x1cf6b16a49062081073140ba04983]),
(0x1307c3c043cffbe1f0000000000,[0x1202500c8f334e0,0x3984e191e028500,0x10c070bd092a8c0,0x100ad2212609c60,0x414e33104f0b800,0x105e4180cd424e0,0x2a18f20dc1380c0,0x188ad23d0709800,0x398a323c0e13020],[699,38,26,22,18,10,6,2,420,1280,944,13,1696,1552,12855,41,1572,1076,29,8875,57,1592,695,53],[0x1ee6b16a4a0a419cc20800ce00817,0x1ee6b16a4a0e520c410180d000871,0x1ee6b16a4a0a419cc20800d200a17,0x1ee6b16a4a0e520c410180d401871,0x1ee6b16a4a062080e62900d602907,0x1af72d8a4a0e6290620800cc04970]),
(0x178043c043c7f9feff000000000,[0x188ad2390709800,0x29c0f190c20a1c0,0x18801398af221c0,0x40467100cf2b480],[315,12855,695,1060,38,42,1440,29,26,22,33,440,944,18,10,6],[]),
(0x17c0403c7c03f8fe7f000000000,[0x290c0188ee0bd00,0x2a1c321c4d09800,0x414e33104f0b400],[443,42,38,1060,1440,30,1436,22,18,10,6,2,33,432,824,13,1680,1536,695],[]),
(0x1738403c7c0c7b1f8f000000000,[0x1890509c0f33880,0x395c41984f0a000,0x39a42a86849c41,0x184ce280e443c40,0x2a0813986f03440],[571,42,38,804,1432,30,22,18,25,1424,1076,1692,10,6,2,8883,13,432,33,1080,1536,695,9007],[]),
(0x1707c3c043cf83e1f0000000000,[0x184ad2212601c40,0x3a06e111e1280c0,0x1202500c8f334e0,0x414e33104f0b800,0xbc4700caa32c80,0x1058d00d2651d60],[699,42,38,26,22,18,10,6,2,420,1408,13,944,1696,29,12855,1552,45,33,1592,1460,695,1076],[]),
(0x4839ce07fc7c18ec7000000000,[0x31c802b46f0b840,0x28de64384a3a480,0x3140e41d2120860,0x384ad219e800c40,0x31c440b80f1b4a0,0x4146223cca02420,0x104eb321a478c00,0x191e2720a9328e0,0x215071bcca12420,0x221e628c4a0a400,0x3886d23cc502020,0x1942a1390779880,0x291e040cca124e0,0x2a0821bcca3a420],[8763,26,18,14,696,6,2,1408,38,1292,695,676,21,1816,41,308,9,1688,952,1440,57,1844,1808,1444,53,29,699,12855],[0x1ee6b16a4a0a4188e10180d8010c9,0x1ee6b16a4a0e61040520c0de01143,0x1cf6ad8a498a7410620800da01158,0x1ee6b16a4a0c51040419c0e2011c1,0x1cd7a98959d061040520c0c604278,0x1cd7ad8a49d061040520c0c405078]),
(0x1c0799c07c0f831f8f000000000,[0x890b391a501860,0x104ad30ce403d00,0x4661250b2b080,0x40c4601caf0b480,0x3a0813146e13c00],[567,46,38,804,1304,30,22,18,1296,10,6,2,428,25,13,8883,33,1076,1336,699,1408],[]),
(0x4781dc07fc8791e8f000000000,[0x188ce2b50703c20,0x2988243ce91a820,0x40865024e133880,0x40467100cf2b880,0x185e5100cd438e0,0x188cd2b8ef0a000,0x188ae23d0709800,0x410c22bc293a860,0x188060bd0e234a0,0x418a323c0a12420],[8763,22,18,812,1424,10,6,2,38,695,804,1296,25,1436,440,1792,41,57,1828,13,53,1460,699,33],[0x1ee6b16a4a0e4198a20800da01017,0x1ee6b16a4a0e520c410180dc01071,0x1ee6b16a4a0e620c410140e001131,0x1ee6b16a4a0e6290620800e4011b0,0x1ae7b16a49cc20810520c0c405107,0x16f7358a4a0e6290620800800600f,0x1af7316a498e20810520c09607007,0x1af7316a49d06290620800d60700f]),
(0x5079bc07fcf821f00000000000,[0x31c60088af4a080,0x25073148310401,0x414e33104f0b800,0x281260a1e221c60,0x40467100cf2b480,0x315e13906a13900],[295,12855,1844,420,10,6,2,695,26,22,18,932,29,1824,12455,13,1668,1200,815,1080,1808],[0x1ee6b16a4a0a419cc20800e601217,0x1ed7314b4a0c2080a419c0e601271]),
(0x5839ce07fc7c18ec0000000000,[0x190a6104ef42400,0x389c03048d1bca0,0x214e93280e1bd00,0x25073148310401,0x80ad22ce87a440,0x810d299e339040,0x88c503d2723460,0x191274384a330a0,0x81274346c32c40,0x3880833c6d28480,0x28ce9110cf0a000],[423,26,18,14,676,695,6,2,292,1804,21,308,1292,1664,696,1816,815,1688,952,1408,33],[0x1ee6b16a4a0a438c460800e80121b,0x1cf6ad8a49d06290620800e601247,0x1ee6b16a4a0e6188a40800ea0124b,0x1ed7314b4a0e6204031140ea01259,0x1cd7ad4c49d061040520c0e601278,0x1ee6b16a4a0e6188a10100ec01349]),
(0xa43c91e4007faf1b8000000000,[0x2218628c4d09c00,0x2140f4304608ce0,0x8ccf39040430a0,0x2218728c4e09800,0x410c728c4f0b800,0x31073148310401,0x410e628c4f0b400],[307,12855,695,688,18,14,25,9,696,6,2,21,1068,29],[]),
(0x53c1f807fcc383e07000000000,[0x190251240833ce0,0x104881b8af3b400,0x419c33944f0a800,0x4188a18121388a0,0x121a509c8f1b800,0x3114248cef42ca0,0x20cc22b4eb0bc00,0x9de3100c82b880,0x3a02303ca233880,0x2a16049ccc22860,0x8e543c6e204c0,0x50d30de521c40,0x4086e23ce501820,0x28d424910b330e0,0x25073148310401],[551,30,1060,12855,22,14,6,2,548,699,808,25,812,1420,1308,1676,1300,1820,564,37,17,12711,312,1080,1428],[0x1cf6ad8a48c45418870800ec0122b,0x1ee6b16a49cc520c480800ee01263,0x1af7298b49101018a71880ea0128b,0x1cf6ad8a49d03104052180e801299,0x1ae7a96c498a4404071880ec012a3,0x1ee6b16a4a0e6290610080f6012a9,0x1ee6b16a4a0e4198a20800f8012e8,0x1cd7ad4c4840311d052180e801389,0x1ee6b16a4a0e6290620800fc01398]),
(0x5781dc07fc8791e0f000000000,[0x188ce2b50703c20,0x414e33104f0a400,0x188cd2b8ef0a000,0x185e5100cd438e0,0x2980911d4120d00,0x888e2b5071ac00,0x188060bd0e234a0,0x40467100cf2b880,0x311e22a46a3ad00,0x398a323c0b12420,0x418a323c0a12420,0x38468100cf2b480,0x219814950b3a800,0x808e3bd0511860,0x25073148310401,0x314e323c0b12420],[699,22,18,10,6,2,812,1424,808,25,1296,12855,1436,1060,1824,679,1460,1832,37,940,45,440,1064,33,41,932,29,13,57,53,1592],[0x1ee6b16a4a0e520c410180f000c71,0x1ee6b16a4a0e4198a20800f201017,0x1ee6b16a4a0e520c410180f401071,0x1ee6b16a4a0e520c410180fa01271,0x1af7298b498e20810520c0e601287,0x1cf6ad8a4a0a720c410180f8012b1,0x1ae7a96c49cc20810520c0e601307,0x1cd7ad4c4950720c410180f801331,0x1ee6b16a4a0e6290620800fe013b0,0x1ee6b16a4a0e520c4101810001471,0x1ed7314b49d0520c4101810001871,0x1af7316a498e20810520c0d203087,0x1ae7b14b49cc20810520c0d205107]),
(0xc839ce03e07c18ec7000000000,[0x1a0a022cc90a840,0x20cc029c4e0bd00,0x101a57a0eb33020,0x104ab2350733c00,0x43c231280c22ca0,0x1904e024e8284c0],[699,46,38,26,18,14,676,12855,1292,21,1068,33,1568,6,2,9,304,1536,49,1588,1816,29,1572,1336,695],[0x1af72d8a499071040520c0d402847,0x1ae7a92b61907290620800d404278]),
(0xa19c83e4007fb99f0000000000,[0x2b10321c4d09800,0x3980f2848262060,0x10ccf29c2c01100,0x31073148310401,0x1b10511c8e09800,0x41c451b40f238c0,0x418a321c4f0b400],[307,12855,695,944,26,13,10,440,5,2,1068,29,21,952,18],[]),
(0xc781dc043c8791e8f000000000,[0x314e82244c0ac00,0x3112351deb2b100,0x38468100cf2b480,0x188ae2350f09c00,0x40467100cf2b880],[699,46,38,22,18,812,1552,25,804,1296,12855,10,6,2,13,436,33,29,1564,41,1312,49,695],[0x1af7314b49cc520c4102010000a71,0x1af7316a4a0e6290620800860600f]),
(0xa3c491e4007fb0fb8000000000,[0x2218628c4d09c00,0x384cf010432a180,0x31073148310401,0x394662218d03c20,0x3888e1b10609400,0x80453a18e33c60],[307,12855,695,944,25,9,6,312,1068,2,21,292,18,33,14,1692,1676,1820],[]),
(0xa78483e4007fa1ff0000000000,[0x31073148310401,0x298640b1023bc00,0x414e33104f0b400,0x19804289e70b100,0x40467100cf2b880],[307,12855,1844,1440,1068,26,22,18,936,1296,10,6,2,13,1792,420,699,1152,29,1680,1464,1460],[]),
(0x1c079bc07c0f821f0f000000000,[0x29d632184a0a400,0x3986e111e1400a0,0x3900e12123284c0,0x33ce2290090a860,0x414e33104f0b800,0x40066104af3b480],[699,46,2,6,10,428,1536,38,13,932,26,22,18,29,1324,1696,49,1296,1080,41,695,1588,1076],[]),
(0x883bce03e06398ec7000000000,[0x31c822b46e0bc00,0x410c728c4a0a400,0x1910b2b9e649d40,0x4453988d1bd00],[8763,26,18,14,696,21,6,2,1536,42,38,1420,695,676,33,9,304,45,1816,948,29,699,1568],[0x18f72d49698e81040520c0d404278]),
(0x8783dc043c4791e8f000000000,[0x92740ca1238c0,0x81ee3a1a619440,0x40467100cf2b880],[8763,22,18,816,1552,25,10,6,2,42,38,804,815,13,440,33,29,695,1564,1060,45,1440,1424,1792,699],[0x18f7356a4a0e62906208008a0600f]),
(0xc783dc043c0791e8f000000000,[0x40467100cf2b880,0x219835a1ea3a4a0,0x315072304a0a400,0x2150c31d4078960,0x3146c12c083bc80],[699,38,22,18,804,1552,816,25,1296,695,10,6,2,33,1312,1068,12847,940,13,41,1564,12859,29,1080,440,45],[0x1ee6b16a4a0e520c4101810201271]),
(0xa83ca1e180cf9f178000000000,[0x110ac080e61bd00,0x2082538d0f33000,0x199814144d010e0,0x90c7430a203c60,0x390c828c4f0b800,0x88ca2b1e441c00,0x31073148310401,0x410c728c4f0b400],[435,22,812,1428,14,560,6,2,296,292,9,1280,699,25,1152,1676,824,12855,33,29,1808,1208],[]),
(0xa19c83e3009fb99f0000000000,[0x188070b8a933100,0x290661040f430e0,0x4186511c8f0b800,0x418a321c4f0b400,0x284664008f130e0,0x31073148310401,0x80451a90923d80],[435,26,940,1432,18,10,2,12859,440,1296,692,21,695,5,1160,29,1072,1800,1696,1824,948,1152,13],[])]

set_option maxRecDepth 9999 in
private def da_15_2 : Ds := [
(0xa9c4c1e3009f98ef8000000000,[0x2090f0142719980,0x31073148310401,0x28ccc3900d43c40,0x104ec3246f43800,0x21d86120251bc00,0x88329d860bd00],[435,26,940,1432,18,14,6,2,312,12859,1292,21,692,695,9,1152,1676,948,12855],[]),
(0xa43c91e0e0e3af1b8000000000,[0x408050988c3bc60,0x410c728c4f0b800,0x8ac1850433ce0,0x90938d8431420,0x3808a2b06612020,0x410e628c4f0b400,0x31073148310401],[563,18,14,684,1420,6,2,296,292,21,699,9,1280,1152,1696,1816,1072,1692,1824,936,1208,692,1328,29],[]),
(0xacc49e201cfc0cf87000000000,[0x315033904f0b000,0x11403098ef23900,0x411a538c4f0a800,0x19caa3018140880,0x104e64386f2b400,0x411a538c4c0a800,0x31073148310401],[563,30,22,14,6,2,300,1408,824,1076,9,1692,8871,1812,33,1292,548,25,1064,12859,1172,1308,699,12855,17],[]),
(0x2078d0e63039be0bc000000000,[0x208683942f33400,0x310030944c3bd00,0x15c81352458581,0x418a321c4f0b800,0x8d87008cf2a880,0x3882b0350479460],[8763,8759,18,10,2,696,1288,436,13,5,1152,176,691,21,33,168,1680,1416,1560,25,688,1828,1184,1536,1820,29,1436,1808,1176,1080,1552,699,57],[0x12f7354c5a0e6290620800e807030]),
(0x2318c4e4b069b38ec000000000,[0x2002231c6f430a0,0x39066120af0b800,0x10ca031c8f43420,0x22022038cf1a4e0,0x328e26adc40a400,0x186c13ce821420,0x10cc03bc8543420],[8763,8759,10,2,440,1280,164,5,691,176,13,1416,21,33,1152,29,1672,948,1820,17,168,1824,1068,1560,25,1300,1552,1536,1440,1304,820,1168,1692,699,8755,568],[0x12f7354c5a0e6290620800ea07080]),
(0x2780d0e63039a1ebc000000000,[0x29027034cc1bc40,0x208683942f33400,0x300892a183089e0,0x400471848e33ca0,0x15c81352458581,0x3d073148310401],[8763,8759,18,10,2,440,1296,692,21,691,688,5,13,1416,1536,25,1552,176,1184,1080,1444,1176,1792,1436,29,33,1680,1152,699],[]),
(0x2438e627800faf067000000000,[0x280283088f1b4e0,0x1002520ccc3bd00,0x220a21982f3b800,0x39a42a86849c41,0x3d073148310401],[8763,8759,22,14,6,2,308,1164,568,17,1280,9,304,29,691,25,1684,824,1536,1428,1664,1068,932,699,33,1440,1436,1812],[]),
(0x2518f8263039ab81f000000000,[0x486188ed2bd00,0x30d00110af0b8e0,0x28523780ec428c0,0x80e42b4cf1a840,0x219a70946f13000,0x25073148310401,0x4092178cab338e0],[8763,8759,10,2,440,1280,180,5,691,176,13,1416,29,25,21,1080,1184,33,1828,1560,1180,940,1556,17,1808,1800,1680,1664,824,1176,1672,699,1300,568,1436],[0x12e7b54b6150621c620800ec07010]),
(0x21988f23c087b99c3000000000,[0x880740caf33080,0x398a82380f1ac40,0x80a72346f32900,0x4c33b0ad43c40,0x302b308aa68c81,0x10c802b0c90bd00,0x188cc3a505791c0],[8763,8759,26,18,10,2,952,1296,676,21,1160,432,13,5,691,29,1432,1576,1664,1844,176,1568,1424,33,1536,1544,1280],[0x12e6bd8b52020290e61880ee07100]),
(0x2ac0ce241c7c14ec7000000000,[0x88c801c6f2b480,0x384032888e43cc0,0x191e1620ca3a4a0,0x4116578c4a0a400,0x39a42a86849c41],[8763,8759,14,6,2,312,1292,548,17,9,560,691,1408,33,1164,25,21,948,1564,1664,1184,816,1560,1172,1304,1792,696,29,1060,1692,699,1820,8755,1712],[]),
(0x25609e27800faa787000000000,[0x99072006f138a0,0x4461b8ec23d00,0x38da41142f02900,0x219871944f0a400,0x418e02b86b0bc80,0x20443b8af33420,0x15c81352458581],[8763,8759,2,184,691,180,5,176,21,1308,1440,1080,29,13,940,25,1536,9,1300,676,17,1176,1168,1548,824,1672,1792,33,1432,560,1292,1428,1808,1544,308,1436,1824,1288],[0x12f7354c5a0e6290620800f607003]),
(0x25c09e27800fa8f87000000000,[0x80451910c33ce0,0x81071186f238a0,0x4040511c8f33460,0x25073148310401,0x28d61791093a8c0],[8763,8759,14,6,2,312,1292,548,17,691,560,9,1536,1164,21,1440,1076,1664,1836,1792,1436,1548,936,33,1432,1428,804,29,8755,53,699,25],[]),
(0x25c09e266033a8f87000000000,[0x3a0460046d23ca0,0x4a73090c1bc80,0x81071186f238a0,0x15c81352458581],[8763,8759,14,6,2,312,1292,548,17,9,556,691,1420,29,1664,1176,21,33,816,1440,1308,1588,1172,680,1792,1696,1436,1536,25,1076,1560,699,8755,57,1556],[0x12f7354c5a0e6290620800f807007]),
(0x2cc09e27800f8cf87000000000,[0x94470188f43860,0x10671050c33ca0,0x391a540c4f0a800,0x39a42a86849c41,0x88e64388f2b400],[8763,8759,30,22,14,6,2,312,1308,1076,33,17,1068,691,9,25,1172,1840,824,1792,1548,1428,1664,1812,548,1292,1536,699,57,49],[0x12e6bd8b51068398a20800fc07007]),
(0x23c0ae24e063b0f47000000000,[0x2043384af33880,0x46e234e643c40,0x4c33890f230a0,0x38cae6858801140,0x827320ad23c60],[8763,8759,18,14,6,2,312,1292,21,676,9,684,691,1420,1536,25,1664,1180,1164,1440,1304,49,53,952,1576,1704,1792,699,8755,1836,1828],[0x12f6b96c51d06290620800fa07007]),
(0x2d80bc25c04789f0f000000000,[0x3882800ccf2b080,0x3082800cef2b880,0x188ad23d0709800,0x39a42a86849c41,0x4082700ccf2b480],[8763,8759,18,10,6,2,440,1296,676,21,13,432,691,1424,33,1664,1180,1536,29,1200,1308,1432,944,1792,824,49,1076,699],[0x12f7354c5a0e6290620800fe0700f]),
(0x243c91e2e0a3af1b8000000000,[0x220a21982f3b800,0x4144e0b4cf19c80,0x3140e0a12219c80,0x410e628c4f0b400,0x194ee7a162201a0,0x810a31d83111e0,0x21dc06996f2a060],[8763,18,14,696,691,6,2,1280,292,9,684,21,1420,296,29,1696,1152,1308,1804,940,1816,33,695,1828,1824,25,1332,53,12851,57,1840],[0x14f725ac5a0c71040520c10004878,0x12f7358b520e6290620800d206138,0x12f7354c5a0e6290620800e607100]),
(0x1a078bc25c047be10f000000000,[0x414e33104f0b800,0x388051848c33d00,0x188ac334e80bc00,0x184ad2214711800,0x298e822c4e0a400,0x11c640a50c280c0,0x40066104af3b480,0x39073148310401,0x88ad2310703c60,0x3d073148310401],[699,22,18,10,6,2,424,1280,812,13,804,25,12851,1424,1168,1696,1564,1068,1192,1448,1200,1460,1464,1316,695,33,29,1076],[0x18d5a5ea71cc2080a41a010200a71]),
(0x343c91e2e0a3af138000000000,[0x104a9230e803cc0,0x38c812a90b03440,0x300ec1a12511020,0x298821a02f038e0,0x410e628c4f0b400,0x5e561d09128c0,0x2904d0b8e643c60,0x384c8100af22460,0x3bc2502c4922860,0x1902f3b84d320a0,0x28c2f3344722d00],[699,18,14,6,2,296,1280,684,29,1420,12851,9,21,1076,1444,679,948,1568,1436,12855,25,824,1328,37,33,53,1816],[0x12c5b54f71d062906208010201507,0x16d7b1ca49d061040520c10204878]),
(0x63c2ae1ce08390e47000000000,[0x104ad238c700d00,0x290c81a42b3a800,0x81ed399c461440,0x81ec419c5111a0,0x119c3620ef0b400,0x20de15a0e92a8c0,0x291e251c6b424c0,0x20de931d4128960,0x3a0811b8af12400,0x405a501c6e30880,0x290e61a8490a000,0x1048d1a18731400,0x2140f3244b19d00,0x1da5620ce0bc40,0x88ed019c479580],[699,2,6,18,14,25,1208,1828,812,33,816,1184,21,1076,1064,9,1580,29,1436,952,932,1704,1304,695,312],[])]

set_option maxRecDepth 9999 in
private def da_16_0 : Ds := [
(0x3fe0ff87fc7fcffbffff000000000,[0x20468100ea324a0,0x6a9835a44f0b800,0x3dcd62d4910401,0x41073148310401],[58,54,50,46,42,38,2,6,10,14,18,22,26,30,33,61,5311],[0x41ee6b16a4a0e629062080000001ff,0x41cd62d4979cc520c4102000200201,0x41cd62d49798a41882041c00400203,0x41cd62d49794831040839800600207,0x41cd62d49790620810731400a0020f,0x3dcd62d49820e62906208000a0021f,0x3dcd62d49820e6290620800060023f,0x3dcd62d49820e6290620800040027f,0x3dcd62d49820e629062080002002ff,0x41ac5a92f71cc520c4102000800601,0x41ac5a92f718a41882041c00c00603,0x41ac5a92f714831040839800e00607,0x41ac5a92f71062081073140100060f,0x418b525ee69cc520c4102001400e01,0x418b525ee698a41882041c01600e03,0x418b525ee694831040839801800e07,0x418b525ee690620810731401a00e0f,0x41ee6b16a49cc520c4102001c01e01,0x41ee6b16a498a41882041c01e01e03,0x41ee6b16a494831040839802001e07,0x41ee6b16a490620810731402201e0f,0x41ee6b16a49cc520c4102002403e01,0x41ee6b16a498a41882041c02603e03,0x41ee6b16a494831040839802803e07,0x41ee6b16a49cc520c4102002a07e01,0x41ee6b16a498a41882041c02c07e03,0x41ee6b16a494831040839802e07e07,0x41ee6b16a49cc520c410200300fe01,0x41ee6b16a498a41882041c0320fe03]),
(0x820007f87fc7fcffbffff000000000,[0x314ef20c500a000,0x78467100ca2a480,0x23d0938c4609400,0x311e801c5028c20],[319,50,46,42,38,1724,1080,26,22,18,14,10,6,2,1956,29,956,1824],[0x3e0e6b16a4a0e629062080008080ff,0x41ee62d496a0e6290620800120820f]),
(0x830003f87fc7fcffbffff000000000,[0x198472140f0c100,0x314ef20c500a000,0x105e7180ca2a480,0x20d093bc4609400],[447,50,46,42,38,30,1080,1820,1724,22,18,14,10,6,2,828,25],[0x3e0e6b16a4a0e62906208000c0807f,0x41ee62d496a0e6290620800340820f]),
(0x838001f87fc7fcffbffff000000000,[0x10cd03bd01200a0,0x290ef30c500a000,0x20468100ef324a0,0x7846c1016551120,0x2904600d0f0c0e0],[8639,2,6,10,14,18,700,1824,26,1816,30,50,46,42,38,575,1720,21],[0x3e0e6b16a4a0e62906208000e0803f,0x41ee62d49698a441c620800360820f,0x41ee5a92d618a441c620800380860f,0x41ee6b16a498a441c6208003a08e0f]),
(0x83c000f87fc7fcffbffff000000000,[0x20ccf2c00811c20,0x20468100f033ca0,0x18828040af390c0,0x3dac5a92310401,0x41073148310401],[8767,30,26,22,1080,1812,14,10,6,2,50,46,42,38,1920,703,1724,61,17,8891,572,53],[0x41ee62d496948341cc208003c00227,0x41ee62d496a0e62882020c03e00263,0x41ee62d496a0c520c4101c040002e1,0x3e0e6b16a4a0e6290620800100801f,0x3e0d62d4970c4101cc522001208201,0x3e0d62d4970c41018a441c03408203,0x3e0d62d4970c41020e629003608207,0x41ee62d4969cc5220620800440820f,0x3e0e5a92d60c4101cc522004208601,0x41ee5a92d60c41018a441c04608603,0x41ee5a92d60c41020e629004808607,0x41ee5a92d61cc52206208004a0860f,0x41ee6b16a49cc520c4102004c08e01,0x41ee6b16a48c41018a441c04e08e03,0x41ee6b16a48c41020e629005008e07,0x41ee6b16a49cc52206208005208e0f,0x41ee6b16a49cc520c4102005409e01,0x41ee6b16a48c41018a441c05609e03,0x41ee6b16a48c41020e629005809e07,0x41ee6b16a49cc52206208005a09e0f,0x41ee6b16a49cc520c4102005c0be01,0x41ee6b16a48c41018a441c05e0be03,0x41ee6b16a48c41020e62900600be07]),
(0xc20007f83fc7fcffbffff000000000,[0x314ef20c500a000,0x78467100ca2a480,0x23d0938c4609400,0x38208184af30880],[319,54,1076,1824,46,42,38,1596,26,22,18,14,10,6,2,1956,29,956],[0x3e0e6b16a4a0e629062080014080ff,0x41ed62d49720e6290620800420820f]),
(0xc30003f81fc7fcffbffff000000000,[0x198472140f0c100,0x314ef20c500a000,0x105e7180ca2a480,0x20d093bc4609400],[447,54,1076,1824,46,42,38,30,1820,1596,22,18,14,10,6,2,828,25],[0x3e0e6b16a4a0e6290620800160807f,0x3e0d62d49720e6290620800460820f]),
(0xc38001f80fc7fcffbffff000000000,[0x10cd03bd01200a0,0x290ef30c500a000,0x20468100ef324a0,0x7846c1016551120,0x180a8090d013ce0],[575,54,1076,1824,46,42,38,30,26,1816,18,14,10,6,2,700,12735,57,21,5299],[0x3e0e6b16a4a0e6290620800180803f,0x3e0d62d49718a441c620800480820f,0x41ee6b16a498a441c620800620860f,0x41ed6396a498a441c6208006608e0f]),
(0xc3c000f807c7fcffbffff000000000,[0x19026040a23bd00,0x41cc42c00e1b440,0x20468100f033ca0,0x4146e23602300e0,0x20ccf2c00811c20,0xde45092d33161],[703,54,2,6,10,14,46,42,38,30,26,22,1076,1812,57,1920,572,12863,33,61,8891,5299,17],[0x41ed62d497148341cc208006400227,0x41ed62d49720c520c4101c068002e1,0x41ee6b16a4948341cc208006a00627,0x41ee6b16a4a0c520c4101c06c006e1,0x41ee6ad4961cc52206208006e0220f,0x41ee6ad496148341cc208007002227,0x41ee6ad49620e62882020c07402263,0x41ee6ad49620c520c4101c076022e1,0x3e0e6b16a4a0e62906208001a0801f,0x3e0d62d4970c41020e629003808207,0x3e0d62d4970c41020e629004a0820f,0x3e0a4b16e68c41020e629006208607,0x41ee6b16a49cc52206208007e0860f,0x41ed6396a48c41020e629008008e07,0x41ed6396a49cc52206208008208e0f,0x41ee6b16a48c41020e629008409e07,0x41ee6b16a49cc52206208008609e0f]),
(0xa01f08003fc7c0ffbffff000000000,[0x2a1c33104f09c00,0x28cee118900a000,0x1ca4188ce0c100,0x90c3ba0609060,0x414e3310500bc00,0x38860304b0221c0],[315,12863,1464,1076,42,38,26,22,18,10,6,2,1936,1828,703,13,952,1696,49],[0x41ee6b1495a0a419cc208007204217,0x41ee6b1495a0e62906208007804233,0x41ee6b1495a0e520c4101807a04271,0x41ee6b1495a0e62906208007c042f0]),
(0x1e000ff87fc7fc7f9feff000000000,[0x314ef20c500a000,0x23d0c38c4609400,0x78467100cd2b080,0x311e801c5028c20],[319,54,50,1852,1068,1064,2,6,10,14,18,22,26,1440,42,1060,1968,38,29,956,45],[0x320f7356a4a0e62906208001c080ff,0x3e0d6396a4a062080e629004c0900f]),
(0x1f000ff87fc7fc3f8fe7f000000000,[0x218471940f0c100,0x30c8f414070c040,0x20d0c3bc4609400,0x105e7180cd2b080],[447,54,50,42,38,1060,1440,30,1436,1852,2,6,10,14,18,22,828,25],[0x320f7356a4a0e62906208001e0807f,0x3e0d6396a4a0e62906208004e0900f]),
(0x1f800ff87fc7fc1f87e3f000000000,[0x19030021e729840,0x290ef30c500a000,0x20468100ef330a0,0x880620d0f3c0a0],[575,54,50,42,38,1060,1440,30,26,2,6,10,14,18,1432,700,45,16831,21,5307],[0x320f7356a4a0e6290620800200803f,0x3e0d6396a498a441c620800500900f,0x3e0e6b16a498a441c620800800b00f,0x41ee6b16a498a441c6208008c0f00f]),
(0x1fc00ff87fc7fc0f83e1f000000000,[0x399010146912880,0x3a0c32c02b12880,0x20468100f033ca0,0x399234144b0a800,0x3956d5012871980],[703,54,50,42,38,30,26,22,1060,1428,14,10,6,2,45,33,61,572,8879,17],[0x41ed6396a4948341cc208008801027,0x41ed6396a4a0c520c4101c08a010e1,0x41ec5b9496a0c520c4101c08e012e1,0x41ee6b16a4948341cc208009003027,0x41ee6b16a4a0c520c4101c092030e1,0x41ee62d496a0c520c4101c094032e1,0x41ee6b16a4948341cc208009607027,0x320f7356a4a0e6290620800220801f,0x3e0d6396a48c41020e629003a09007,0x3e0d6396a48c41020e62900520900f,0x3e0e6b16a48c41020e62900660b007,0x3e0e6b16a48c41020e62900820b00f,0x3e0b525cd60c41020e629008c0f007,0x41ee6b16a49cc5220620800980f00f]),
(0x3e000ff87fc3fc7f9feff000000000,[0x314ef20c500a000,0x23d0d38c4609400,0x78467100ce2b480,0x388c12bd1000c80],[319,54,1852,1072,1068,1568,1064,46,1060,42,38,2,6,10,14,18,22,26,49,956,29,20671],[0x360f7316a4a0e629062080024080ff,0x3e0d7316a4a062080e62900540a00f]),
(0x3f000ff87fc1fc3f8fe7f000000000,[0x114c8190103bc20,0x20d0d3bc4609400,0x314ef20c500a000,0x105e7180ce2b480],[447,54,46,42,38,1060,1568,30,2,6,10,14,18,22,1564,828,25,5307],[0x360f7316a4a0e6290620800260807f,0x3e0d7316a4a0e6290620800560a00f]),
(0x3f800ff87fc0fc1f87e3f000000000,[0x208f033d00184a0,0x290ef30c500a000,0x20468100ef334a0,0x486194ef44040],[575,54,46,42,38,1060,1568,30,26,18,14,10,6,2,1560,700,49,20927,21,5307],[0x360f7316a4a0e6290620800280803f,0x3e0d7316a498a441c620800580a00f,0x3e0e6b16a498a441c620800840e00f]),
(0x3fc00ff87fc07c0f83e1f000000000,[0x41cc30148912820,0x3a0aa3412359180,0x20468100f033ca0,0x52d28830ae334e0,0x298f04a14158180,0x315cc6a16750120],[703,54,2,6,10,14,46,42,38,1060,1568,30,26,22,33,1556,49,572,8883,61],[0x41ee6b16a4a0c520c4101c09a020e1,0x41ee6ad49620c520c4101c09c022e1,0x3e0d7316a48c41020e629005a0a00f,0x3e0e6b16a48c41020e62900860e00f]),
(0x7e000ff83fc3fc7f9feff000000000,[0x314ef20c500a000,0x23d0e38c4609400,0x311e801c5028c20],[319,50,46,42,38,1060,1696,26,22,18,14,10,6,2,53,956,29,5307],[0x3a0f6b16a4a0e62906208002a080ff,0x3e0e6b16a4a062080e629005c0c00f]),
(0x7f000ff81fc1fc3f8fe7f000000000,[0x118f043c80184a0,0x20d0e3bc4609400,0x314ef20c500a000],[447,50,46,42,38,1060,1696,30,22,18,14,10,6,2,1692,828,25,5307],[0x3a0f6b16a4a0e62906208002c0807f,0x3e0e6b16a4a0e62906208005e0c00f]),
(0x7f800ff80fc0fc1f87e3f000000000,[0x10c100a1e7218a0,0x290ef30c500a000,0x20468100ef338a0,0x4472911033c60],[575,50,46,42,38,1060,1696,30,26,33,1688,18,14,10,6,2,53,700,21,5307],[0x3a0f6b16a4a0e62906208002e0803f,0x3e0e6b16a498a441c620800600c00f]),
(0x7fc00ff807c07c0f83e1f000000000,[0x398022a08a1a420,0x3990a2c12369180,0x20468100f033ca0,0x41ac5a928398a1,0x416003986c12c80,0x4a1ca2998768160,0x2a0ea499a158d80,0x5a98e424f0334a0],[703,50,46,42,38,1060,1696,30,26,22,33,14,10,6,2,1684,53,572],[]),
(0xfe0007f83fc3fc7f9feff000000000,[0xde45092d33161,0x9a0838c042bc40],[319,54,50,46,42,38,1060,1824,29,26,956,22,33,18,14,10,57,6,2],[0x3e0e6b16a4a0e629062080030080ff]),
(0xff0003f81fc1fc3f8fe7f000000000,[0xde45092d33161,0x3120879c2201460],[447,54,50,46,42,38,1060,1824,33,30,25,22,18,828,14,10,6,57,2,1180],[0x3e0e6b16a4a0e6290620800320807f]),
(0xff8001f80fc0fc1f87e3f000000000,[0xde45092d33161,0x41cd62d4941cc1,0x826290ef44060],[575,54,50,46,42,38,1060,1824,33,30,26,1816,21,18,700,14,10,57,6,2],[]),
(0xa01f0c001fc7c0ffbffff000000000,[0x2a1c321c4f09800,0x8904338f028c00,0x28cee118900a000,0x80cc241c712060,0x80432988e440e0,0x414e3310500bc00,0x3120e414471bc20],[443,12863,42,38,30,1692,1076,12603,22,18,10,6,2,1936,1464,13,703,53,49,824],[0x41ee6b149598a41a0e208009e04217,0x41ee6b14959cc8290620800a004233,0x41ee6b14959cc520c410200a204271]),
(0xa01f038063c7c0ffbffff000000000,[0x8ca0338823c100,0x18810099c5410e0,0x408ae20c263c000,0x188ae2051039800,0x890600cae3c080,0x320803942f1c040,0xde45092d33161],[571,42,38,30,1080,1688,18,10,6,2,1680,22,432,820,1536,1948,12731,8883,49,1724,61,13,12863,5295,703],[0x41ee6b1495a0e520cc20800a404287,0x41ee6b1495a0e2080c520c0a604383])]

set_option maxRecDepth 9999 in
private def da_16_1 : Ds := [
(0x8c1f038063c7fcffbe1f0000000000,[0x18810399c541020,0x188ae2051039800,0x2186f11e0028500,0x38c06104ae42480,0x188080c0ee2a8c0,0x2a0c121c6f04040,0x8d093c1c601440,0x184ea40a05011c0,0x7012851c6b0b040,0x8d647090a3a400],[571,46,38,8875,30,1080,22,18,1680,10,6,2,420,1948,1332,1280,41,13,12731,828,61,53,703],[0x41ee6b16a4a0e520cc20800a804887]),
(0x9c1f038063c7fcf83e1f0000000000,[0xce51048e32500,0x1041070d2752160,0x12030019c4194e0,0x384c1856752120,0x4184f19e00204a0,0x386a141275a020,0x2a0c121c6f04040],[571,42,38,8879,30,1080,22,18,1680,10,6,2,420,13,45,1412,12731,703,1724,1460],[]),
(0x220f09c031c3e0ffbffff000000000,[0x305e0388902b860,0x190e12985003d00,0x104ec321c480c00,0x29d0f040c218480,0x395c3310500bc00,0x4e53406243880,0x194c83c00413c20,0x3888e1c0c809400,0x28c2f040c23a080,0x1a0809ca223860,0x80ae21a0810ce0,0x290c81c00f11c20,0xde45092d33161,0x41073148310401],[8767,8763,26,18,14,700,6,2,1536,42,38,312,1676,703,1944,21,1816,1568,61,956,57,1976,1932,29,1460,45,699,9],[0x41ee6b1495a0a438c460800aa0021b,0x41ee6b1495a0e6188a40800ae0024b,0x41cf635495a0e6204031140ae00259,0x41ee6b1495a0a4188e10180b2002c9,0x41ee6b1495a0e61040520c0b600343,0x3e0e6ad4961c86189010140b000349,0x41cf635495a0e6290620800b600358,0x3dd05b54961c83104062a00ac003c1,0x3e0e6ad4961c83315020800ac003c8,0x360f7316a4a0e6290620800700c0c0,0x3a0f62d49698e81040520c07a0c240,0x3a0f62d496a0e61040520c0a20c2c0,0x41ee6b16a4a0e6290620800c00c640,0x41ee6b16a4a0e6290620800c20c6c0,0x41ee6b16a4a0e6290620800c40ce40,0x41ee6b16a4a0e6290620800c60cec0]),
(0x20f10f0007c61cffbffff000000000,[0x88f0438c023c60,0x419e3394500b400,0x121c509c901bc00,0x219c7194500b000,0x886723cb003900,0x4ce2bc8811e00,0x1dc81bc8a12420,0x4088f1c0e609400,0x808f31e0540c40,0x188070c0a433900,0x41073148310401,0x10e0708104338a0],[8767,8763,30,22,14,6,2,316,1556,42,38,820,1692,25,1920,1804,703,1684,1548,568,57,1792,49,1948,1084,9,5295,45],[0x41ee6b149598a8390620800ac00227,0x41ee6b14958c48398a40800b00022b,0x41ee6b14959cc520c480800b400263,0x3a0f62d4969101018a71880ae0028b,0x3e0e6ad4961d03104052180aa00299,0x3a0f62d4969905384041880b0002a3,0x41ee6b1495a0e6290610080b8002a9,0x41ee6b1495a0e6290620800ba002b8,0x41ee6b1495a0e4198a20800bc002e8,0x3dd05b5496040311d052180aa00389,0x41ee6b1495a0e6290620800be00398,0x3dd05b549610672a0c20800ba003a8,0x360f7316a4a0e6290620800740c007,0x3a0f62d4968c41014873200780c201,0x3a0f62d4968c41014883980a00c203,0x3a0f62d49698a41a0e20800a60c207,0x41ee6b16a49cc520c410200c80c601,0x41ee6b16a49cc520c480800cc0c603,0x41ee6b16a4a0e6290620800ce0c607,0x41ee6b16a49cc520c410200d00ce01,0x41ee6b16a49cc520c480800d20ce03,0x41ee6b16a4a0e6290620800d40ce07]),
(0x21e10b8023c43cffbffff000000000,[0x1890e240e609400,0x40467100d02bc80,0x188cf2b91009c00,0x188ce2bcf00a000,0x38468100d02b880,0x10607180cf2b880,0x188060c08f438e0,0xde45092d33161,0x41073148310401],[8767,8763,22,18,820,1680,10,6,2,42,38,444,1552,25,1920,1792,1696,699,57,49,1724,61,13,1084,53,1464,45,703],[0x39f05b149698a41a0e20800b600217,0x41ee6b1495a0e520c410180ca00271,0x3e0e6ad49620a720c410180bc002b1,0x3dd05b5496150720c410180bc00331,0x39f05b14969cc4194410200ba00391,0x41ee6b1495a0e6290620800d6003b0,0x360f7316a4a0e6290620800760c00f,0x39f05b14969cc2080a41a00720c201,0x39f05b1496a0e20808331409e0c203,0x39f05b14969cc20810520c0a40c207,0x41ee6b1495a0e6290620800e00c20f,0x39f05b58a49cc2080a41a00d80c601,0x39f05b58a4a0e2080833140dc0c603,0x41ee6b16a4a0e520cc20800e20c607,0x41ee6b16a4a0e6290620800e60c60f,0x41ee6b16a4a0e520c410180e80ce01,0x41ee6b16a4a0e2080c520c0ea0ce03,0x41ee6b16a4a0e520cc20800ec0ce07,0x41ee6b16a4a0e6290620800ee0ce0f]),
(0xc01ec8007c03fc7fbffff000000000,[0x2a1c33104f09c00,0x38ca40b90604040,0x28cee118900a000,0x188ed43a0409800,0x414e3310500bc00,0x388102182e19500],[315,12863,1336,1072,38,1068,26,22,18,10,6,2,1936,13,1568,703,53,46,952],[0x41ee6a92c5a0a419cc20800d804217,0x3dd06a92b62020188e62900c804233,0x3dd06a92b618e2080a41a00c004271,0x41ee6a92c5a0e6290620800da042f0]),
(0xc01ecc007c01fc3fbffff000000000,[0x2a1c321c4f09800,0x114c408c0e3c100,0x10c2031dd02a080,0x2a1d009c64100c0,0x1a1d031c4509000,0x410e03142f1c040],[443,12863,46,38,1568,1068,22,18,10,6,2,1564,824,703,13,53],[0x41ee6a92c598a41a0e20800dc04217,0x3dd06a92b60408188e62900cc04233,0x3dd06a92b61cc2080a41a00c204271]),
(0xa01f078043c7c0ffbffff000000000,[0x18807440812b8c0,0x188ae2218609c00,0x414e3310500bc00,0x10c070c0ac33900,0x3146f12201200e0,0x10cec2b8900a000,0x890600cae3c080,0x188ae2410709800,0x3986f03502204a0,0x2187710690a840,0x41073148310401,0x398a32400f13420,0x188260410e2b0e0],[703,42,38,26,22,18,10,6,2,432,1536,948,1680,12859,13,49,1952,61,1588,1468,1080,53,29,45,12863,699,57,1724],[0x41ee6b1495a0a419cc20800de00217,0x41cf635495a0c2080a419c0de00271,0x41ee6b16a4a0a419cc20800e400617,0x41cf6356a4a0c2080a419c0e400671,0x41ee6b1495a0a419cc20800f001217,0x41cf635495a0c2080a419c0f002271,0x39f05b1496a062080e62900e004307,0x3a0f62d496a0e6290620800e008370,0x360f7316a4a0e62906208006e0c100,0x3a0f62d496a062080e629007c0c300,0x3a0f6ad8a4a062080e62900da0c700,0x41ee6b16a4a0e6290620800f60cf00]),
(0x8ce100787c07fcffb1f8f000000000,[0x8ca733c8204100,0x40810099e5190e0,0x40865004d023ce0,0x40caf208263c000,0x320a121c501b800,0x1888f304e544000,0xde45092d33161],[575,46,38,804,1304,30,22,18,1296,10,6,2,436,1664,1820,12859,53,1084,1336,13,8887,699,5299],[0x3a0f62daa49902080e520c0e208887,0x3e0e6ad8a49062081073140ce08983]),
(0x8c1f078043c7fcffbe1f0000000000,[0x40cae2400711820,0x188270408a324a0,0x18405120ee34080,0x414e3310500bc00,0x8064134a93a8c0,0x398a82400f1b440,0x1808e2c10611c20,0x10c104a144099c0,0x398a32400f13420,0x10148491cc1ac20],[703,46,38,26,22,18,10,6,2,420,1280,948,1680,12859,13,1824,41,1700,1080,8875,61,29,1724,57,699],[0x41ee6b16a4a0a419cc20800f200817,0x41ee6b16a4a0e520c410180f400871,0x41ee6b16a4a0a419cc20800f800a17,0x41ee6b16a4a0e520c410180fa01871,0x41ee6b16a4a0e520c410180fc02871,0x41ee6b16a4a062080e62900fe04907,0x41ee6b16a4a062080e629010005907,0x3a0f62daa4a0e6290620800e608970]),
(0x9e01078043c7fc7f9feff000000000,[0x188ae23d0709800,0x98052410713c60,0x3850f30ca224000,0x21c6d43e01300a0,0x10465020ee34080,0x198402a1e724020],[319,12859,1596,1068,1064,26,22,18,10,6,2,1440,1060,29,42,699,38,444,53,1796],[0x3e0e6b16a4a0e6290620800f60900f,0x3e0e6b16a498a41a0e20800c409017,0x3e0e6b16a4a0e6290201880d009033,0x3e0e6b16a4990520c4101c0e809071]),
(0x9f0100787c07fc3f8fe7f000000000,[0x2a1e321c4e09800,0x104683141023ce0,0x19de112006240a0,0x3944e1920030500,0x1a1f031c4509000,0x414e22186e0c000,0x10cc50a1e704080],[447,12859,42,38,1440,1060,22,18,10,6,2,13,828,1436,699,53,1812],[0x3e0e6b16a4906629d020800ea09017,0x3e0e6b16a48408188e62900d209033,0x3e0e6b16a49cc2080a41a00c609071]),
(0x9ce100787c07fcc7b1f8f000000000,[0x88b023cc019d00,0x320a121c501b800,0x188c72bc900a000,0x8c8f288e604100,0x404e500c9013cc0,0x20a7519c27b481,0x88ad33e0801c60,0x188af220f009800],[575,42,38,804,1432,30,22,18,10,6,2,436,1424,25,1820,1664,1084,1700,45,13,1464,699],[0x3e0e6b16a498e20810520c0ec09087,0x3e0e6b16a49062081073140d409183]),
(0x9c1f078043c7fcf83e1f0000000000,[0x40cae2400711820,0x1882b041c749940,0x80ae2212611c60,0x4144f19201380c0,0x414e3310500bc00,0x102091856772140,0x321b020de1388a0,0x18405120ee34080,0x948591cc1a420],[703,42,38,26,22,18,10,6,2,420,1408,948,13,12859,1680,1824,45,1700,61,29,1464,53,699,1724,1080,57],[0x41ee6b16a4a0a419cc208010201017,0x41ee6b16a4a062080e629010405107,0x3e0e6b16a49d06290620800ee09170]),
(0xbe01078043c3fc7f9feff000000000,[0x188ae23d0709800,0x384403149043c60,0x10465020ee34080],[319,12859,1568,1072,1068,46,38,1060,42,29,26,22,33,18,948,699,444,10,6,2],[]),
(0xbf0100787c01fc3f8fe7f000000000,[0x2a1e321c4e09800,0x121e709883040a0,0x114c8190103bc20,0x414e3310500b800],[447,12859,46,42,38,1568,1060,33,13,10,436,30,6,2,699,1816,49,828,22],[]),
(0xbce100787c063cc7b1f8f000000000,[0x19c30019e511100,0x88af201061a4e0,0x11c25400cf1c080,0x888d2be0819c00,0x2c1cb2192762140],[575,46,42,38,804,1560,30,22,18,25,1552,1080,1820,10,6,2,8887,13,436,49,33,1084,1664,699,9011],[]),
(0xbc1f078043c7c0f83e1f0000000000,[0x9484b88c0ac60,0x8c0a741225a180,0x414e3310500bc00,0x48dae0098159140,0x1882b0414449d80],[703,46,42,38,420,1548,26,22,18,10,6,2,13,948,1536,1824,12859,29,49,1680,1724,699,8883],[]),
(0x420ec9c03e031c63bffff000000000,[0x305e0388902b860,0x21c603144f0c100,0x2a1e21c0cc3ac80,0x80ae21a0810ce0,0x2980f41d6120860,0x414811c0cc02c40,0x395c3310500bc00,0x104ed321c480c00,0x2220628c4c0ac00,0x214624400b0b0e0,0x11c6e240c809400,0x2902b13d0681c60,0x414871c00c12c20,0x414871c00c32c40],[8767,26,956,1696,18,14,6,2,46,684,699,1548,38,1664,1944,21,308,61,1816,49,1568,1072,1708,1932,57,12859,8883,29,9,703],[0x41ee6a92c5a0a4188e101810a002c9,0x41ee6a92c5a0e61040520c11000343,0x3e0e5a92c698a74106208010600358,0x41ee6a92c5a0c51040419c112003c1,0x3dd06a92b61d061040520c0e408278,0x3dd06ad8a49d061040520c0f008878]),
(0x41e0cb8043c23c47bffff000000000,[0x188cf2b91009c00,0x315032400c12c20,0x1206502cef30480,0x40467100d02bc80,0x188060c08f438e0,0x188af2410709800,0x188ce2bcf00a000,0x410a23400b3b060,0x18607100cf2b880,0x419e48144c0ac60],[8767,22,18,820,1680,10,6,2,46,38,812,699,1552,25,1920,1692,49,444,61,1964,1568,53,57,13,703,12859,33],[0x41ee6a92c5a0e4198a208010600217,0x41ee6a92c5a0e520c4101810800271,0x41ee6a92c5a0e620c4101410c00331,0x41ee6a92c5a0e62906208010e003b0,0x39f06292b69cc20810520c0e408307,0x360f7292c5a0e62906208008e0c00f,0x3a0f5a92c698e20810520c0a80c207,0x3a0f5a92c69d06290620800fe0c20f,0x41ee6b16a4a0e520cc20801140c607,0x41ee6b16a4a0e6290620801160c60f]),
(0xe0ec9c07fc31c639f0f8000000000,[0x4002412cc92a860,0x1a0812a4cc12c00,0x102060a0a93a880,0x28d0f040c1208e0,0x8203720e9128c0,0x28e007a0cb3b080,0x414801c0eb0b040,0x8304f42c692a880,0x8206438a93a840,0x8904040ca2a460,0x28e0643c4b230e0,0x2220628c4c0ac00,0x408270408a324a0],[703,46,38,26,18,14,684,12859,1548,6,2,1280,292,33,9,49,21,1944,41,1312,61,1568,57,1324,1572,1336,1596,699,29,12863],[0x41ee6b16a4a0a4188e1018118020c9,0x41ee6b16a4a0e61040520c11a02143,0x41cf6a92c5a0e62906208011a02158,0x41ee6a92c5a0e61040520c11c02343,0x41cf6b16a4a0e62906208011c02958,0x3a0f6292b699071040520c0fc04247,0x3a0f6a92c599071040520c0fa06047,0x39f062daa49907290620800fc08878,0x39f06b16a49907290620800fa0a078]),
(0x8c1ec3807fc63cc7be1f0000000000,[0x40cb0238c708040,0x4461ace92a880,0x184ce20905040e0,0x38c45400d00b880,0x10cca2ba0801c20,0x29c6f1120030500,0x804d19d464a1c0,0x320a121c4f1c000,0x10207184aa224c0],[571,46,812,1560,38,30,22,18,1552,10,6,2,420,8875,1948,1280,13,41,1324,1080,49,1596,57,703],[0x3dd06a92c598e20810520c11406087]),
(0x9c1f838063c63cf83e1f0000000000,[0x188c92b88809c00,0x8c8e288e604100,0x11c2400cce424a0,0x220a031c700bc40,0x140690396809d40],[571,50,816,1688,42,38,30,22,18,1680,10,6,2,420,13,25,8879,45,1408,1080,53,703,1724],[]),
(0xde0cb807fc23c47a1f0f000000000,[0x188af3390704020,0x3116361e0a424a0,0x314e822c4a0a400,0x188070c0ae43cc0,0x29901240ec12c60,0x38468100d02b880,0x418a32400c12c20,0x311434a20c3aca0,0x315302214758180,0x399c08106a0a440,0x10c060c0ef2b880,0x18604100af438c0,0x40467100d02bc80],[703,46,38,22,18,804,1296,812,10,6,2,25,1552,12859,41,1920,1308,440,1568,1964,49,1828,61,33,1572,699,57,29],[0x41ee6b16a4a0e520c4101811e00a71,0x41ee6b16a4a0e4198a208012002017,0x41ee6b16a4a0e520c4101812202071,0x41ee6b16a4a0e629062080124021b0,0x41ee6a92c5a0e520c4101812602271,0x41cf6b16a49d0520c4101812602871,0x360f7292c5a0e6290620800940c00f,0x39f06b16a4a0e6290620801000e00f])]

set_option maxRecDepth 9999 in
private def da_16_2 : Ds := [
(0x301f878043c400f83ffff000000000,[0x188e50989062000,0x31073148310401,0x214e11820830980,0x40467100d02b880,0x414e3310500bc00,0x31c5590690a840,0x188070c0ab438c0],[307,12863,1852,944,26,22,18,38,1328,10,6,2,432,703,1572,1792,13,1936,1340,45],[0x41ee6b16a4a0a419cc208012801217,0x41cf5b1aa4a0c2080a419c12801271]),
(0x320f89c031c3007c3ffff000000000,[0x21510188cc38020,0x2198728c4d0a000,0x9d861147040080,0x214ec3341043c60,0x104ec32c7043800,0x3950f040c218480,0x120300148661c60,0x214c11c18f01c40,0x31073148310401,0x1902f040c8288e0,0x808e1c0c53a040,0x214683418713c20,0x221e21b0e9334a0,0x81874386b32440],[435,12863,304,6,2,38,26,18,14,688,699,12595,9,1792,1724,1932,57,1464,1944,1328,956,33],[0x41ee6b16a4a0a438c4608012a0121b,0x3e0e6b12a59d062906208012801247,0x41ee6b16a4a0e6188a408012c0124b,0x41cf5b1aa4a0e62040311412c01259,0x3dd04b1aa59d061040520c12801278,0x41ee6b16a4a0e6188a101013001349]),
(0x450f423c4003fcdc3ff78000000000,[0x221a728c4f09800,0x28c4d090f032000,0x308e32851003480,0x410c728c500bc00,0x221a628c4e09c00,0x102030b50b224a0,0x105a80408b2a4c0,0x410e628c500b800,0x2920640c4f0b800,0x102040b5093acc0,0x2a0672402e33c40,0x88086c0c93aca0],[311,12863,1332,1072,18,14,6,2,696,9,1568,1932,703,692,1408,1804,21,45],[0x41ee6b16a4a0e620ca208012e0240f,0x41ee6b16a4a0e6188a40801320244b,0x41ee6b16a4a0e62906208013402478,0x41cf6b12a5a0c7188a40801320248b,0x41cf6b12a5a0c729062080134024b8,0x41ee6b16a4a0e61040520c136024c3]),
(0x30f18f0007c01cc3bffff000000000,[0x20980304e82c060,0x104881bcb03b800,0x390300304641460,0x41c4c0b46f2c0c0,0x219c7194500ac00,0x2150031c301b040,0x61d681b48a2a4c0,0x80ae30e0712080,0x10c070c0a4438c0,0x299043ac2d64060,0x88af3390301200,0x86f2c0e409900,0x29d61620891b4c0,0x291a060d0b3a4c0,0x2a04c218e11c000],[563,38,30,1072,12859,22,2,6,14,560,703,12723,25,1692,820,1804,1724,312,1920,556,1948,1428,1328,33,568],[0x3e0e6b12a58c45418870801300122b,0x41ee6b16a49cc520c4808013801263,0x3a0f5b12a69101018a718812c0128b,0x3e0e6b12a59d031040521812a01299,0x39f04b16a698a440407188130012a3,0x41ee6b16a4a0e62906100813e012a9,0x41ee6b16a4a0e4198a2080140012e8,0x3dd04b1aa5840311d0521812a01389,0x41ee6b16a4a0e62906208014201398]),
(0x31e18b8023c03c87bffff000000000,[0x188cf2b91009c00,0x188ce2bcf00a000,0x414e3310500b000,0x10c070c0af33900,0x218a83b40c12c20,0x18607100cf2b880,0x38468100d02b880,0x40467100d02bc80,0x315832402d3ad00,0x398a32400c12c20,0x418a32400d13020,0x291613204d3b000,0x88af3220401c60,0x315032400c0b440,0x219216150d3ac00],[703,38,22,18,10,6,2,812,1424,820,12859,1680,25,1696,1072,1820,12851,1724,49,940,1952,45,440,944,53,952,33,57,1920,699,61,13,29,1328],[0x41ee6b16a4a0e4198a208013a00217,0x41ee6b16a4a0e520c4101813c00271,0x39f06ad8a498a41a0e208011c00617,0x3a0f62daa49cc520c4102012600671,0x3e0e62d2d520c520c4101c11e00a71,0x41ee6b16a4a0e520c4101814401271,0x3a0f5b12a698e20810520c12801287,0x3e0e6b12a5a0a720c41018140012b1,0x39f04b16a69cc20810520c12801307,0x3dd04b1aa5950720c4101814001331,0x41ee6b16a4a0e629062080146013b0,0x3dd04ad8d5190520c4101c11e02271,0x41ee6b16a4a0e520c4101814802871,0x3a0f5256c698e20810520c0f804287,0x39f05a54c69cc20810520c0f808307]),
(0x4467407c4003fcf83ffcc000000000,[0x1b50511c8f09800,0x14243a1a334040,0x38ccd204a810200,0x3a0661381023ca0,0x2b50321c4e09800,0x41ca323c2e140c0,0x188060bcb03ad00,0x80822acf06a460,0x290c33c1a80b840,0x695660106a12420,0x68d26008ab22820,0x94cd41c801c040,0x4184e04083384a0,0x38ccd004a814080],[311,12863,1332,1072,26,18,10,2,952,21,703,1568,948,5,1408,1944,1928,1820,1808],[0x3a0f6b12b52062298e408013202417,0x41ee6b16a4a0e62906208014a0243c,0x41ee6b16a4a0e62906208014e02455,0x3dd06b1495a0e52186208014c0245c,0x3e0e6b169520e51888608014c02474,0x41ee6b16a4a0e629062080150024c3,0x41ee6b16a4a062080e6290154024c5,0x41cf6b12a5a06239820290154024d1,0x3dd06b1495a062218e5080152024d4]),
(0x44f1423c4003fcdc3ff87000000000,[0x3888f1b50609400,0x28c4d090f032000,0x308e32851003480,0x221a628c4e09c00,0x3a0440b8cf2c060,0x21d202a1ae34060,0x35073148310401,0x21b01942721840,0x98ab4360410c00,0x305a80406b208a0,0x2140e0c0e618900,0x6916530c4a0a400,0x80c86bc6a12ce0],[311,12863,1332,1072,18,14,6,2,696,21,1568,1804,703,948,1920,1948,1820,25],[0x41ee6b16a4a0e628c4408014c0241b,0x3e0e6b169520e62906208013402487,0x41ee6b16a4a0e6188a40801520248b,0x41cf6b12a5a0e62040311415202499,0x3dd06b1495a0e61040520c134024b8,0x3a0f6b12b520e4188c1014154024c9]),
(0x45e1407c4003fcf83ff0f000000000,[0x88ed41883040a0,0x35073148310401,0x2180329e016a040,0x414e3310500b800,0x40467100d02bc80,0x10c080c0ab3bcc0],[311,12863,1852,1332,1072,26,22,18,952,8879,10,6,2,1408,1568,13,444,1168,1920,1704,29,1808,37,9267,703],[0x3a0f6b12b520a4198e208013402417,0x39f06b14b4a0e2080a419813402471]),
(0x8c1ec7807fc43c87be1f0000000000,[0x10cce3820409500,0x29d232184c0ac00,0x896800cc93a880,0x398a32400c12c20,0x31ca32400f42c40,0x414e3310500bc00,0xa0471808e340a0,0x188270408a324a0,0x2980f21da358980,0x806d111c749540],[703,46,2,6,10,424,1280,38,26,22,18,940,1572,1552,49,1324,41,16955,29,13,1952,57,61,1084,1080,699],[0x41ee6b16a4a0a419cc208015602017,0x41cf6a92c5a0c2080a419c15602071,0x41ee6a92c5a0a419cc208015802217,0x41cf6b16a4a0c2080a419c15802871,0x3dd06a92c59c620810629011606107,0x3e0e6b16a49d06290620801160a170]),
(0x9ce180787c07c0c7b1f8f000000000,[0x188cc2bc8809c00,0x8c8f288e604100,0x80461a50d2b080,0x8d0d381e411600,0x320e02144e1c020],[575,50,8887,42,38,804,1432,30,18,22,10,6,2,432,13,25,33,1084,699,45,1464,1424,1668],[]),
(0x9c1f878043c43cf83e1f0000000000,[0x485188ea424c0,0x102091856851dc0,0x414e3310500bc00,0x44740cae34080,0x1006a0c1c449d60,0x948591cc1a420],[703,50,2,6,10,428,1408,42,38,26,22,18,944,13,1456,420,16955,29,45,1680,1952,53,1080,1724,699],[]),
(0x220e79c07fc3e06398ec7000000000,[0x395c3310500bc00,0x28de92220659d40,0x410c728c4a0a400,0x291011c0ca02c40,0x23d0d28d6749940,0x20e092a1e750960,0x104ec321c480c00,0x28e09221e158940],[8767,26,956,1568,18,14,6,2,42,38,676,699,1420,21,1944,1536,304,45,61,1936,8879,33,29,1592],[0x360f62d49718e81040520c0fc08278]),
(0x21e07b807fc43c4791e8f000000000,[0x3148c4412250d60,0x20a333c8912820,0x40467100d02bc80,0x312092a18359d40,0x38464100ae440c0,0x418832c0eb0a840,0x10c27040ae43cc0],[8767,22,18,816,1552,10,6,2,42,38,804,699,25,1424,45,1564,1920,444,1956,61,1440,33,1840,57,703,13,1572],[0x41ee6b16a4a0e520c4101815a02071,0x41ee6b16a4a0e620c4101415c02131,0x41ee6b16a4a0e62906208015e021b0,0x320f7356a4a0e62906208009c0c00f,0x3a0f6b16a49d06290620801040e00f]),
(0x31e07b807fc43c0791e8f000000000,[0x188ce2bcf00a000,0x315835a20a3a480,0x315072304a0a400,0x418a722c4a0a400,0x10c27040ae43cc0,0x10c250408f3b8c0,0x2920b3218348940,0x40467100d02bc80,0x2992351e0c42c80,0x219ab2a18748140,0x312092a18359d40,0x398a32400c12c20,0x214e93218080d60,0x2310d3154059d20,0x188af2410709800,0x599a74300a2a480],[703,38,22,18,804,1552,816,10,6,2,25,1296,16955,1340,12847,940,1952,41,12863,45,1820,440,1592,1956,33,952,1460,944,29,699],[0x41ee6b16a4a0e520c4101816001271,0x41ee6b16a4a0e520c4101816202071,0x41ee6b16a4a0e520c4101816602271,0x41ee6b16a4a0e520c4101816802871,0x41ee6b16a4a0e62906208016a029b0]),
(0x620e79c03e03e06398ec7000000000,[0x4a80f42cad23060,0x40da46154058520,0x1020809867238a0,0x1950a23e0749960,0x1950f2196750520,0x21c5808ed0b0c0,0x2146a7a20759920],[703,50,2,6,304,1664,42,38,26,18,14,676,33,9,21,8879,12863,956,1420,45,1696,1944,53,312,1700,29,699],[0x41ee62d496a0e62906208016408278]),
(0x61e07b8043c43c4791e8f000000000,[0x21588699674c140,0x315072304a0a400,0x40467100d02bc80,0x188ae23cf00a000,0x331074b40b2a880],[703,50,2,6,10,42,38,22,18,816,1680,25,804,1424,699,13,33,444,12863,29,1692,45,53,1184],[]),
(0x71e13b8003c43c8791e8f000000000,[0x291a051d2c42cc0,0x2912753570620c0,0x38468100d02b880,0x40467100d02bc80],[703,46,38,22,18,812,1552,25,804,1296,699,10,6,2,33,29,12855,1076,1312,948,1564,49,16959,13,41,444,952],[]),
(0x41e0fb8043c23c4791e8f000000000,[0x4a965601a823cc0,0x322092914158d80,0x291a98216761940,0x62d24521af2c0c0,0x38444180ae34100],[8767,22,18,820,1680,25,10,6,2,46,42,38,804,819,444,13,33,29,699,1692,1060,49],[]),
(0x61e0fb8043c03c4791e8f000000000,[0x3114059d2d2b100,0x40467100d02bc80,0x321b02912c59d40,0x34102214070b060],[703,42,38,22,18,804,8879,25,820,1680,10,6,2,1424,33,12851,944,29,1692,1084,12863,13,45,1072,1440,699,444],[]),
(0x460f443c18067cbc3fef8000000000,[0x199a509102040e0,0x1904f038e8334a0,0x910390cd08ca0,0x11d060048d1c0a0,0x390c828c500bc00,0x2984f0b8e824060,0x298811c10e3bc40,0x298881c02e3bc40,0x410c728c500b800,0x10c2d3101039500,0x190ad3282f438e0,0x680480a88b3a460],[439,12863,22,1556,816,14,572,6,2,1152,300,1804,8879,9,1676,564,37,292,45,1932,703,1468,1828,12859,33,1332,1408],[0x41ee6b16a4a0e4198a208016c0240f,0x41ee6b16a4a0e3118a408016e0248b,0x41cf6b12a59d03118a408016e0250b,0x41ee6b16a4a0e520c4608017002583]),
(0x4467407c3004fcf83ffcc000000000,[0x10c070bcad32d00,0x94d0434e400860,0x40c24119a7040a0,0x284471900d440c0,0x418a321c500b800,0x398651380f24100,0x214260384d3a500,0x31ca323c3013900,0x19c414408603ca0,0x4451a50b6c080,0x15666906a12420,0xd26688ab22820,0x280cd404871c040,0x4184e04083384a0,0x40ced004a614080],[439,12863,26,1560,944,18,696,10,2,1408,5,703,45,1928,1076,1416,1952,1824,1808,1332,33],[0x3a0f6b12b5186229d0408016e02417,0x41ee6b16a4a0e6290620801720243c,0x41ee6b16a4a020398a418817402515,0x41ee6b16a4a0a4398620801760251c,0x41cf6b12a5a0a4188e608017602534]),
(0x4671483c3004fc7c3fec7000000000,[0x48b2bd07119a0,0x2888669d0104060,0x40c872880d34020,0x104ed32c7043c00,0x395e3310500b800,0x204409db0198a0,0x35073148310401],[439,12863,26,1560,944,18,14,696,6,2,21,1804,1332,1920,703,1412],[0x3a0f6b12b518a440c470801760241b]),
(0x450f423c0e071cdc3ff78000000000,[0x100a723470404c0,0x40470234a0118e0,0x104ad180f031100,0x40804304f02b460,0x408a123466040e0,0x410e628c500b800,0x2900f3c0c218500,0x384901b4a232000,0x2220128ccf3b840,0x9436850b3a4c0,0x410c728c500bc00,0x191012c00f33840,0x1904f0b8d041ca0],[567,18,14,688,1548,6,2,300,292,1408,12859,1152,9,703,1952,37,1820,1076,45,1696,952,53,828,1460,1824,696,21,1332,29],[0x41ee6b16a4a0e61040520c17a024c3,0x41ee6b16a4a0e62906208017c02507,0x3dd06b1495a0c71040520c17802543,0x3e0e6b169520e61040520c17802583]),
(0x473143c401c7e0c3bfe67000000000,[0x205a0408a63c060,0x391c540c500a400,0x2984d0ad1023c60,0x21470389a1400c0,0x105063bc702b800,0x411c538c4d0a400,0x290e140c50034c0,0x1006f2160831c20,0x88ce2c0e301100,0x1a16069cca2a480,0x199206950b3a880,0x418b01904d09c00],[567,30,22,14,6,2,304,1536,828,1080,1180,12863,1428,1828,37,1164,17,1964,1332,1940,1820,1704,703,1928,33],[0x41ee6b16a4a0e629062080178024b8,0x41ee6b16a4a0e62906208017e025e0]),
(0x510f323c0e071cbc371b8000000000,[0x3050938da401440,0x888d180c53c100,0x10527521666c000,0x410c728c500bc00,0x18440b0ea2a460,0x35073148310401,0x1020b305456a120],[567,38,8875,18,14,688,1548,6,2,292,300,9,1408,21,12863,1696,1280,41,700,1944,29,16823,1460,703,25,1952],[])]

set_option maxRecDepth 9999 in
private def da_16_3 : Ds := [
(0x50e4cc478007c33bff78000000000,[0x11428300f023860,0x184051110d340e0,0x316004388c13c20,0x219a7194500bc00,0x20c2513c1033500,0x4118080ccb2bce0,0x2982313c0e44080,0x4c9589e3431c1,0x100ed4388509a00,0x20c2f040a233500,0x41073148310401,0x20e066a04b03c20,0x2090d2c06709800,0x8909334e381000,0x316047202c13c00,0x3140f0c06223900,0x221a71c00f12c20,0x321c72c00f13020],[8767,8763,22,14,6,2,312,1420,572,1152,308,9,1812,1664,703,1792,1556,824,1676,37,1568,57,1572,25,1952,53,1180,61,1072,1972,699,33,17],[0x41ee6b16a4a0e6290620801800042b,0x41ee6b16a4a0e3118a40801820050b,0x41ed72d8a4a0e628c4408018200523,0x41ee6b16a4a0e62906100818400529]),
(0x41e4a1c6301cc5e3fff0000000000,[0x285e3200f0434c0,0x80441b5102a4c0,0x290481bc2e340e0,0x38de2438cc240a0,0x305e0434f02ac80,0x10c0c0b90539200,0x299c12404f3b460,0x418a321c500bc00,0x3a1c613c6a230a0,0x321a703c2b228a0,0x41073148310401,0x292073382f1b440,0x292063b46f0b800,0x29da28102e03cc0,0x299c18104f1b4e0,0x305e8800ed22ca0,0x2900e0c04d39860,0x299c8240ef1b440,0x214c24380f1c0e0,0x29da8240cf0b800,0x290e0434700bcc0],[8767,8763,18,10,2,700,1160,440,1408,180,5,1680,695,1544,1152,1568,1664,1808,53,1564,1936,164,21,1800,952,1432,820,61,13,1340,1084],[0x41ee6b16a4a0e6080a4188186004c5,0x41ee6b16a4a0e629020188188004d1,0x41ed72d8a4a0c729062080188004d4,0x360e7a56c51c86188202a018200531,0x360f72d2c51cc4188a808018200534,0x320f7356a4a0e62906208012a0e030,0x360e7a56c518a43a06208014c0e410,0x35cf8292c59907290620801760e430]),
(0x5464f046301cc0fbff5c000000000,[0x80d02b90d19040,0x80641350e340a0,0x284022186d3c100,0x1a1c5118900bc00,0x219c80bc101b440,0x315e141c7012c80,0x80a33b90914080,0x4501b50e310a0,0x1a1c511c900b000,0x219c51b4500bc00,0x82077146913480,0x18a057208f0b000,0x290ee6a0227ac00,0x82022b90d1a480,0x201e13390a13460,0x95c60408d1a440,0x18a04438ef0b000,0x41073148310401,0x95c70404d22460,0x1a1c51408f0b000,0x4c22b9101b480,0x1a1c61408f0b000,0x18a00438ec23c20],[8767,8763,10,2,444,1152,184,695,180,1544,13,1952,1800,1436,5,1792,1688,1428,1664,1568,692,61,53,1928,932,1068,57,1432,1172,1680,17,1440,1944,568,1972],[0x41ee6b16a4a0e62906208018a00435,0x3dae8296961506390201881820043c,0x35ee8296c498481948708018800447,0x360e7a56c50c483142021c1880044d,0x41ee6b16a4a0e62906208018c0046c,0x41ee6b16a4a0e62906208018e00495,0x41ee6b16a4a0e629062080190004c3,0x3dae82969618e541020188190004cc,0x3e0e6b16951d062906208018200513,0x360f72d2c51ca100cc820818a00515,0x41ee6b16a4a0e62902018819200531,0x41ae7a56a614e64106208019200534,0x360e7a56c51ca83102018818c00543,0x31f07352a5950621c620801300e010,0x35ee8296c498872a0620801540e410]),
(0x4c6489c4b034c763ff9c000000000,[0x398050b90d1c040,0x188d02bc2e21d00,0x195e64388c3c040,0x38da52082f34000,0x220030bcb012ce0,0x18890438272bcc0,0x3106d140e809400,0x391c833cb01b440,0x31c601351023820,0x25073148310401,0x314030b9093c040,0x21c030bccd14100,0x41073148310401,0x391c833cad1a840,0x188874383033ca0,0x19d102382233ca0,0x19c0f0b90581840,0x188e0440cf090a0,0x1a20511c2f010c0,0x188a433c2e440e0,0x1882e01a042a0e0,0x18a082bc2e3b080,0x121c42bccc1a8e0,0x18833c0a113500,0x205e68010b1b4e0,0x1a1c1140af330e0],[8767,8763,10,2,444,1152,172,695,180,1544,13,5,1408,1692,1800,1440,1936,1816,57,1556,1664,53,564,1724,61,1952,1424,1928,1568,1068,1176,676,1820,1688,948],[0x3e0e6b169520a438c203081880041d,0x3dd06b14959ca3410203081880044d,0x41ee6b16a4a0e6290620801940045c,0x41ee6b16a4a0e62902018819600471,0x39ed8298b49ca31208608018800474,0x3dae8296960c462902041c1800048d,0x39f06b14b488c13906801418a004a5,0x35d07a54c588c4394201a0184004b1,0x35f072d4c48cc239488080180004b4,0x41cf6b12a594e44182018819600551,0x39af8292b608a838c8608018800554,0x39b07a54b614883982018818c00570,0x3dae82969614231188041c18a00585,0x3a0f6b12b51cc440c20114192005a1,0x39f06b14b4a0c439462080182005b0,0x360e7a56c51cc5110201a0184005c1,0x360f72d2c51cc518888080180005c4,0x3a0f6b12b51cc541062080182005e0,0x320f7356a4a0e62906208012c0e080,0x360e7a56c51907290620801520e480]),
(0x46641e43c043ce1bffcc000000000,[0x10c060bc8d440e0,0x4a723870424c0,0x419a419c500bc00,0x188a8234d00ac00,0x31c832bc0c44040,0x398020bc8e1c100,0x405e01b84d3c0c0,0x39868138900bc00,0x419a703c2e12860,0x405e03b4ce14060,0x40dc23b4cf0c000,0x41073148310401,0x419a71386f0a800,0x409c303c2d3a8c0],[8767,8763,26,18,10,2,956,1168,684,1416,436,21,1560,695,1664,1552,53,1816,1928,57,1792,164,33,5,1152,1424,1076,5291],[0x320f7356a4a0e6290620801380e100,0x35f072d4c4a062080e62901500e500]),
(0x5e04a1c6301cc5e3ff0f000000000,[0x214411b4f0038c0,0x280c20906d3c100,0x1202500cd03bc80,0x188e82bc900b800,0x4a323cf043440,0x89a700c9033ca0,0x3c0451a50e230c0,0x820233cab43460,0x4a233ced1c100,0x214c20b80d1c0e0,0x5051b45023cc0,0x18a067208f2b0e0,0x189070b81023ca0,0x4c9589e3431c1,0x41073148310401,0x292073382d1a440,0x18a083bcae03020,0x18a083bcce0b000,0x99e70410b13460,0x18a074382f2b080,0x299c8240ed1a440,0x18a07438cf2b080,0x29da8240ce0a400,0x19de51400e43020,0xa1a7040cf2ac80,0x99e70404d42c60,0x29da82400e32420,0x18a04438cc3bca0,0x292003b4690b8c0],[8767,8763,18,10,2,444,1168,696,1408,180,695,1544,21,1680,1800,1808,1440,1564,13,1928,1844,1432,57,1072,952,61,1852,1920,804,1664,5,53,703,33,29,25],[]),
(0x6b049c441c3e063bfea7000000000,[0x3840311890438a0,0x20e026a0c93aca0,0x380a60888f44060,0x1048f1b8b039800,0x4118580c4b0a400,0x394460b41023c60,0x11c8f438b001820,0x4c9589e3431c1,0x20e074344b324a0,0x291e680c4d0ac00,0x1050e23cc5040e0,0x29c0d0c0c21bc80,0x399e37144d0a800,0x395c478c4d0a800,0x38828040af23860,0x399e3710500b400,0x104083c08f2b8c0,0x88e60406f2b880,0x11e060808f2b860,0x90e2c0c339020,0x388080c06e23ca0,0x395c47982d04040,0x31c251351023860],[8767,8763,14,6,2,316,1164,556,564,695,1536,9,1920,1820,1420,17,1688,53,1440,1792,824,1428,57,1692,1816,1844,61,692,1468,1948,1060,29,1828,8759,25,703,21],[0x3a0f6b12b514e41984102019600469,0x3a0f6b12b51c862840312019000561,0x41ee6b16a4a0e62906208019800568,0x41ee6b16a4a0e628c4408019a00583,0x41ee6b16a4a0e62906208019c00598]),
(0x55843c478007cc3bff53000000000,[0x19a70a06f24040,0x80903386813ce0,0x89e7238d043400,0x418e42bc500b000,0x190c12b50b14000,0x10dc43b5090c000,0xa1a613c7023800,0xa1a72387013c00,0x3a025040821b8c0,0x21a613c6e22820,0x80c8238703bc40,0x4443bc7033900,0x806413cad34100,0x80881b8cd140e0,0x9e7238cd42820,0x5043b4ce1c040,0x41de23388c0c000,0x21a72386f12820,0x41073148310401,0x384464408e28060,0x219a81bc500ac00],[8767,8763,2,188,1180,952,695,180,1432,5,1664,1564,1792,1428,21,1952,1164,828,1920,1160,1560,312,1800,61,1556,1424,564,1672,1568,1944,684,1680,1420,1084,25,1332],[0x3e0e6b169518a74106208018400447,0x35ee8296c49048298e30801920044b,0x35cf8292c5910228ce60801920048b,0x3dd06b149598e54086408018400493,0x35f072d4c498e829043080192004c3,0x41ee6b16a4a0e6290620801a4004d4,0x3dcd8298958865418e40801840050b,0x39f06b14b4a0a7218430801860051c,0x41ee6b16a4a0e6290620801aa00534,0x41ed72d8a490662a0e20801a40054c,0x35cf8292c59cc41146808018600554,0x39ed8298b49847220a308018600594,0x3dae82969608e430ca80801a400598,0x320f7356a4a0e62906208013e0e003,0x35cf8292c59844014233a014e0e401,0x35cf8292c5a08611c650801740e403]),
(0x57043c478007cc3bff47000000000,[0x18448200cd2c0e0,0x121b001de408dc0,0x199a7214500ac00,0x104af238d041c00,0x419c3794500b000,0x20e066944b0a400,0x88871b8d043400,0x28d82810cb3a500,0x4088e1bcf009800,0x121b0019c3091e0,0x408af238c704020,0x4c9589e3431c1,0x89060406e2bce0,0x41de3718500b000,0x20e002b4cb12420,0x121a50406e23c20,0x121a50c00f23860,0x120030c0ce23ce0,0x8804440ae33ce0],[8767,8763,14,6,2,316,1164,556,564,695,17,1664,1432,1568,1420,1792,1676,9,1564,1920,1080,57,1172,816,61,1952,1964,932,1428,1824,684,703,1828,33],[0x41ee6b16a4a0e62906208019e004d8,0x360f72d2c52083118a70801960050b,0x360f72d2c520c53840418819000523,0x41ee6b16a4a0e6290620801a000538,0x41ee6b16a4a0e6290620801a200558,0x41cf6b12a5a0c7290620801a200598]),
(0x57043c466019cc3bff47000000000,[0x30404120ef1c0a0,0x99d0015e869c40,0x1048f1b8d041c00,0x121a379c1033820,0x30da7290500ac00,0x88c8040ef23460,0x315e3690500ac00,0x4c9589e3431c1,0x40dc5390500b000,0x291a680c4b0a400,0x21a7338aa13c20,0x820e321a410de0,0x391c580c4c0a400,0x119c5791b00a000,0x41073148310401,0x41de470c4c0a800,0x308040c10f1b4e0,0x102064348f2b820,0x120040c0ee2bc60,0x315e468c4b0a800,0x8804440ae33ce0],[8767,8763,14,6,2,316,1164,556,560,695,9,1920,1548,17,1432,1664,1824,1180,1952,53,1944,1792,828,1204,1688,57,1172,692,61,1428,1564,1080,1964,1968],[0x41ee6b16a4a0e6290620801a6004d8,0x41ed72d8a498a8390620801a600538,0x41ee6b16a4a0e6290620801a800558,0x35cf8292c5a0c7290620801a2005e0,0x320f7356a4a0e6290620801400e007,0x35cf8292c594c7204031201320e401,0x35cf8292c594e82040618816e0e403,0x360e7a56c520e6290620801780e407]),
(0x73043c478007cc3bfe67000000000,[0x10de7090d02b400,0x10470238cd38100,0x29803104ef24100,0x11da50a0901b800,0x208ed2c06809800,0x399c3414500b000,0x99c31150f040e0,0x4c9589e3431c1,0x208080c0ad38cc0,0x314080c0e223c60,0x41073148310401],[8767,8763,30,22,14,6,2,316,1180,1080,1428,816,17,1664,695,1564,53,1676,45,1792,1420,1556,564,9,1920,57,61,828,33,25],[0x3e0e6b16950c48398a408018c0042b,0x3dd06b1495a0e3118a408018c0048b,0x3db072d49620e628c4408018c004a3,0x35ee8296c488e430ca10201a4004a9,0x3a0f6b12b520c7290620801a2004b8,0x39af8292b620c419ca20801a2004e8,0x39ed8298b4906831ca20801a2005a8,0x320f7356a4a0e6290620801420e007,0x35f072d4c484031148732014a0e401,0x35f072d4c48403114883981720e403,0x35f072d4c490662a0e208017e0e407]),
(0xcc80483c4e031c7c37fbf000000000,[0x219e828c4e09c00,0x3888d1bcc809400,0x1151009003798e0,0x28868204067c0e0,0x3d073148310401,0x395a430c500b800,0x8ef32cb043420],[319,12859,1304,808,804,38,33,699,18,14,6,956,21,1804,1820,2,9],[]),
(0xcd80483c4e031c7c27f3f000000000,[0x19de82184e09400,0x200704144779820,0x198813951003840,0x3d073148310401,0x8ef32cb043420,0x888b199e501d00,0x48b2b507119e0],[447,12859,38,1308,932,18,14,6,2,308,9,26,29,696,1664,699,33,1804,21],[]),
(0x610f4239c005e0dc1feff000000000,[0x221a728c4f09800,0x100860b5051c0e0,0x2984d410e104060,0x221a628c4e09c00,0x410e628c500b800,0x410c728c500bc00],[311,12863,1312,1064,1060,38,29,9,6,300,2,692,18,14,703,1408,25],[]),
(0x60674079c00730f81feff000000000,[0x1b50511c8f09800,0x29c904344330020,0x184a76a20201880,0x2b50321c4e09800,0x41864138302bce0,0x418a321c500b800,0x35073148310401],[311,12863,1312,1064,1060,38,21,18,696,5,2,948,26,703,13,10,1944],[]),
(0x61e14079c0043cf81feff000000000,[0x30c8809c0d2c040,0x35073148310401,0x414e3310500b800,0x30d070360229020,0x40467100d02bc80],[311,12863,1852,1312,1064,1060,38,26,22,18,952,10,6,2,1408,29,444,1808,1552,703,49,9259],[]),
(0xcc0641e43c043ce1bf9fc000000000,[0x398a82384f0b000,0x195e010487440c0,0x398a8238500b000,0x19101114ef040c0,0x31c2f020902b860,0x409c508cf033400],[447,12859,38,1284,164,26,18,10,436,21,2,5,13,952,1672,699,944,1084,1560,29,1696,1816,1428,1552],[]),
(0xcc0e43c478007cc3bf1f8000000000,[0x41c8c181e1288c0,0x104033a0ce2c080,0x315043ac2f1b000,0x906700910334a0,0x29d608208f33060,0x190c22b4ef0ac00,0x3d073148310401],[575,38,292,1288,30,22,14,6,2,1280,1080,564,9,1820,1676,8883,1428,17,812,1420,12859,1564,41,25,1840,1468,699],[]),
(0x620f44399803e0bc33f9f000000000,[0x200d02b44809c60,0x390c828c500bc00,0xa070208cd01ca0,0x20c30399a011500,0xde45092d33161,0x11d1020403334a0,0x3160773d0a22460],[439,12863,38,1304,804,14,572,6,2,1536,300,9,22,1300,25,1804,1408,564,699,1932,17,304,1568,1948,1076,828,1592],[]),
(0x4f045c44e031ca3bff87000000000,[0x88ad238f0020c0,0x44341caf34080,0x119e36a02e040e0,0x104ae2351031c00,0x290ee6a0227ac00,0x119e471c2d04100,0x10403340ee234a0,0x388ad23cd00a000,0x88043c06d33ca0,0x388050c10d19880,0x118040c0e81b8a0,0x41073148310401,0xa1a6795c714000],[8767,8763,18,14,684,1420,6,2,316,1164,688,21,1664,1568,53,695,1548,1436,1708,57,37,9,1920,1700,61,1468,1792,1084,1840,8759,703],[0x35cf8292c59cc520d0208019c0040f,0x39f06b14b4a0c5390620801a6004d8,0x39ed8298b49905390620801a600558,0x39af8292b618a8390620801a600598,0x35cf8292c5a0e620ca20801a0005c8,0x320f7356a4a0e6290620801440e007,0x360e7a56c51cc5104041a012e0e401,0x360e7a56c520e51040620c16c0e403,0x35cf8292c5a0e61040520c17c0e407]),
(0x50f423c2e051cdc3ff78000000000,[0x298624100f3c020,0x2144f0b8d019d00,0x1a1672144f09800,0x8805340eb43480,0x2a186709f021c60,0x21de0709882c060,0x9a07100ad22c60,0x418450bc1023460,0x3088d1c10709400,0x28e0179d0e33080,0x88c941da301600,0x3216468c4f0a800,0x291071c00f33840,0x2902e13ce644060,0xa040990b2b4e0,0x41073148310401,0x11823040eb234a0,0x394861c00e13020,0x2920640c4f0b800],[8767,18,14,700,1180,6,2,1152,300,699,1408,688,9,1548,1696,1932,61,1084,21,1944,1580,1432,944,57,1964,1952,49,53,1972,12855,33,8879,25,703],[0x41ee6b16a4a0e61040520c1ac004c3,0x41ee6b16a4a0e6290620801ae08478,0x2dcf4c14d619071040520c11e09078,0x260f7354c5a0e6290620800f80c138,0x320f7356a4a0e6290620801280e100,0x35cf8292c5a0c7290620801340e500])]

set_option maxRecDepth 9999 in
private def da_16_4 : Ds := [
(0x76047845c023c87bfe4f000000000,[0x3882800cd02b480,0x188af238d00a000,0x3082800cf02bc80,0x188ce2b51009c00,0x415c08106c12420,0x188270408f434c0,0x4c9589e3431c1,0x4082700cd02b880,0x10c24040ed2bcc0,0x395a08106b12420,0x10cad43ce60c000,0x41073148310401,0x90d340e519020,0x315e78106c0ac40,0x188050c10f3b880,0x188050c0cf438e0],[8767,8763,18,10,6,2,444,1168,684,436,695,13,1920,1664,1552,1436,1792,1692,1568,948,1432,53,1184,1828,61,828,1080,1964,703,57],[0x360e7a56c518a41a0e208019800417,0x35cf8292c598a720c410201a600471,0x360f72d2c518e520c410201a6004b1,0x360e7a56c51cc520c410201a600531,0x360e7a56c51cc520c4102019e005c1,0x41ee6b16a4a0e6290620801b0005d0,0x320f7356a4a0e6290620801460e00f,0x360e7a56c51cc520c410201360e401,0x360e7a56c520e6080622901700e403,0x360e7a56c51cc520d0208017a0e407,0x41ee6b16a4a0e6290620801b20e40f]),
(0xd0f423c2e051cdc2f178000000000,[0x19ca0224cc13820,0x105464a17001da0,0x1902e13ce62c100,0x410e628c500b800,0x1c440b0ca1a4a0,0x104eb0360652120,0x8a0859da932800,0x2a180718f01bc80],[703,38,18,14,6,2,292,1280,688,9,300,12855,1408,1548,21,29,1824,1076,41,1828,1308,1432,700,1964,1456,1976,25,12863],[0x41ee6b16a4a0e6290620801b402307]),
(0x150f423c2e051c9c3ff78000000000,[0x290703bc4c438c0,0x4144f0b8d021c60,0x4144f0b8c718080,0x104073208d1c0a0,0x104ad22d1031c00,0x2a182718903bc60,0x1c440b0cb1a4a0,0x2920640c4f0b800,0x1020931da509160,0x806d3a164114c0,0x395261904e0b000,0x11928595b009c00,0x190ef2a18270200,0x1a182718aa3bc80,0x10403340eb234a0,0x30607100ad22c60,0x290e81c00c13820,0x4c911da45a200,0x28d062400e3bc40,0x4182503c4d22860,0x99255a050034e0,0x20e063bc4c2b900],[703,18,14,6,2,292,1152,688,12855,1548,29,1080,1580,1696,1432,1828,1180,944,9,828,57,1972,21,45,53,61,12863,699,33,25],[0x35c9829ec594c81040720c1ba00cc3,0x258b729ed81d062906208016002307,0x39f06b12b518e8290620801b402507,0x360f72d2c520c5390620801ba04598,0x39a97aa0b620e61040520c1b408478,0x2dd063d2d51d061040520c16009078]),
(0xc41e47845c023c87bfff0000000000,[0x188ae3351009c00,0x1050600c902b8e0,0x414e3310500bc00,0x88ad21d2819800,0x3120b41d8278ca0,0x2990722c4f0b000,0x10c070c08e434c0,0x88051b0c923900,0x1882404109338a0,0x41073148310401,0x88e5180d023500,0x418a32400f13020,0x398822c10f1ac20,0xcee2410611420,0x31503240ec0bc40],[703,22,18,10,6,2,420,1152,816,812,1552,12855,13,1692,1824,1424,1572,1072,25,1460,940,1592,61,1340,57,8871,49,1596,699,53,33,29],[0x41ee6b16a4a0e4198a20801b600417,0x41ee6b16a4a0e520c410181b800471,0x41ee6b16a4a0e4198a20801ba00617,0x3db072d2a61902080a419c1b400c71,0x3dae8256a620c2080a419c1b401471,0x31cb4c1ed51cc2080a41a016001871,0x41ee6b16a4a0e520cc20801bc02487,0x41ed72d8a49d0520cc20801bc04507,0x3e0e6b169520e6290620801b2085b0]),
(0xcc0e45c44e031ca3bf1f8000000000,[0x2910b301e1188e0,0x290f030c4f0a000,0x41c901984f09400,0x21cc11941043c40,0x29c430bc0644080,0x408c7004ae24060,0x28e0c3a166209e0,0x101a8838ea32420],[575,38,292,1288,18,14,6,2,1280,688,684,9,12859,1420,21,1548,1692,1824,1688,1468,312,1816,699,828,29],[]),
(0xcc1e47845c023c87be1f0000000000,[0x188ae335070c000,0x40c46004ae240e0,0x4ee3250419440,0x410e33142f04040,0x10d4849dcd04020,0x88051b0c923900,0x189474a1b00b800,0x94849dcd1ac20,0x80c08104ea224a0],[703,38,22,18,10,6,2,420,1280,816,13,812,12859,1424,25,1552,1692,1824,41,940,1572,12855,1460,1592,1328,699,1596],[]),
(0x110f323c2e051cbc371b8000000000,[0x104ed2a50400cc0,0x2144f0b8c744060,0x410c228c303bc00,0x892851db032c00,0x21de0709882c060,0x98054088d3c060],[8767,18,14,700,1436,6,2,1408,38,292,9,699,1280,688,21,1696,1548,1932,300,41,1956,1304,1952,25,1836,703,1972],[]),
(0x10f1323c2e051cc3b71b8000000000,[0xa04301cb023cc0,0x4088f1b4f009800,0x3900e0a186188a0,0x410e61c00e11420,0x10023424ef234c0,0x98450410a1a480,0x1910b399c128200],[8767,18,14,684,1420,6,2,38,292,699,1280,9,688,21,25,1696,316,1920,1432,1548,1948,808,41,1572,1968,1460,695,29,33,1952,12855,57,1976],[0x25ed72d4c820c71040520c1b408287,0x2e0e7b1aa4a0c71040520c1580a107]),
(0x150f323c2e051cbc37138000000000,[0x104a9234f0020c0,0x1c440b0cb1a4a0,0x904098702b4e0,0x40c802983013ce0,0x1041069d4859920,0x1a1472144f09800,0x4cb81d4511120,0x2910638c500b800,0x38ca222d0c03820,0x2182c11528180e0],[703,18,14,6,2,300,1408,688,12855,1548,9,296,29,1280,1436,1696,932,12839,1596,1076,25,1304,804,21,12863,37,1576,1464,808],[0x41ee6b16a4a0e6290620801be02907]),
(0x30f1323c2e041cc3b71b8000000000,[0x2142c138d03a060,0x104063a08f2c060,0x984304aa3a460,0x99f00092851da0,0x96f305a448d40,0x390c828c500b000,0x1060d019e549d40,0x2182c11528180e0],[703,38,18,14,6,2,292,684,1420,25,1280,699,9,1076,1328,12855,21,12851,1824,820,1304,41,956,1572,1948,33,53],[0x41ee6b16a4a0e6290620801c008287]),
(0x52e1378403c7c047a1f0f000000000,[0x10caf338f00a000,0x414e3310500b400,0x21d832984a0a400,0x1880409d1033ca0,0x290eb4a142684c0,0x29d70219406a120,0x810c33940a42440,0x311b029d6350120],[703,38,2,6,10,22,18,804,1424,812,432,25,1296,699,13,1536,12863,1328,41,16951,1824,1308,29,956,1340,1460,444,53,33,1836],[0x3e0e6b16a4a0c2080a419c1be00a71]),
(0x21e04a19e3043c5e0e673000000000,[0x21460134f033820,0x18907080902bcc0,0x11dee4114018520,0x10c8a2a1c139a00,0x280820990d1c0e0,0x1c1c63a08a2a440],[8767,8763,18,10,2,38,420,695,188,696,13,1288,1552,29,5,1408,1800,21,1808,440,692,25,1440,1928,1084,33,1432,1844,41,1308,703],[]),
(0x208e46c1d606e09394ea7000000000,[0x20d0029c5033c20,0x80472a08e1c0c0,0x116080806d31c80,0x4102a03cc719520,0x3406b4308248140,0x88ec299a801200],[8767,8763,14,6,2,312,1420,38,548,17,572,9,1536,25,1292,695,33,1952,29,1084,1948,1432,948,1940,41,1312,1436,1792,1812,21,700,703,1932,1852],[]),
(0x20f045c1ce061ca398ec7000000000,[0x41827008901b8a0,0x20450a4ef1b880,0x990d2c0e301040,0x815e440c4a0a400,0x10205798ee0b500],[8767,8763,18,14,688,1548,6,2,38,676,21,312,1420,9,695,1292,33,1920,1792,1560,1436,41,1312,824,57,1956,1964,25,703,1712],[0x2e0f7358a4a0e6290620801260c107,0x2e0f7358a4a0e6290620801680e007]),
(0x22b049c1c1c29c639f0f8000000000,[0x3840311890438a0,0x104a43810f34060,0x894349e0f03900,0x221a280ceb330a0,0xde45092d33161],[8767,8763,14,6,2,316,1548,38,292,556,9,17,695,1280,33,1420,1792,1440,1920,1820,952,1428,1816,1948,700,29,21,1064,824,12855,61,703,41,1840,25,1844],[0x2e0f7358a4a0e62906208011c0c087]),
(0x227046c1d6031c9394ea7000000000,[0x10025398901bd00,0x104032a0ee240c0,0x80432a4ee220c0,0x1998742caa82480,0x2198051d301ad00,0x1a16051530230c0],[8767,8763,14,6,2,316,1548,38,548,17,556,9,695,1292,33,25,1436,1792,1432,1976,1312,1556,21,956,1568,1920,1664,1304,29,1948,703,41,948,1812],[]),
(0x23c04cc1c1c07c339f0f8000000000,[0x20c25134103bcc0,0x31403104ee24100,0x1050383ce922800,0x3918280d0b334a0,0xde45092d33161,0x82057a08912860],[8767,8763,22,14,6,2,316,1556,38,292,824,9,695,1280,33,25,17,1420,1792,1932,572,1924,1964,1440,29,1064,1436,41,1812,703],[]),
(0x23604781dc013c8791e8f000000000,[0x3082800cf02bc80,0x188af234d009c00,0x4082700cd02b880,0x315e34904b0a800],[8767,8763,18,10,6,2,444,1552,38,676,21,684,13,695,1296,33,1792,1436,41,25,1920,948,1568,1304,1664,1432,1564,828,1080,703,61,53,1424],[0x2e0f7358a4a0e62906208016a0e00f]),
(0x250e5239ae05e0dc28f00000000000,[0x2212728c4f09800,0x118050a1303b460,0x1a51001424118e0,0x104cc81d6849000,0x214c21a03003ce0,0x28dc98194823ce0],[295,12863,804,9,6,2,308,703,29,300,1664,1432,304,1688,1696,25,33,1844],[]),
(0x241e5a19e307c05e0e630000000000,[0x398a32244f0a000,0x380890990514060,0x8cc4101102a4e0,0x188892a82e3c100,0x504494e3140c0,0x291a881c2f038c0,0x315013b46f24000],[423,12863,18,10,13,440,424,5,2,703,176,33,932,21,804,1800,1664,1432,25,1948,1688,1680,1408,952,1972],[]),
(0x24c65899cb0670761a680000000000,[0x21825189074c000,0x288c019c8e44020,0x111c01a0b033ce0,0x4a0a41ac500a800,0xde45092d33161,0x18e9230702b420],[295,12863,804,1560,548,699,420,10,21,444,5,2,172,1424,33,180,1664,1800,1688,1084,1680,25,1692,1336,17,13,956,1928],[]),
(0x26e05899cb023c761a680000000000,[0x118e900c81440a0,0x25073148310401,0x1a007818812a440,0x399e41b4500b800,0x880938ccf240a0,0x3808233cb01b420],[295,12863,804,1560,420,10,695,164,2,33,188,17,21,564,1288,440,13,956,5,1800,1664,25,1816,948,29],[]),
(0x246651e1bc0730e1a1f00000000000,[0x10cc409c082c120,0x31c2303cae44040,0x2841030ce44a040,0x404671389033400,0xde45092d33161,0x10ccd3ad04815e0],[295,12863,164,2,699,420,10,932,26,21,18,688,1536,5,952,436,29,13,1416,1944,12855,1304,1672],[]),
(0x18f055c1ce07fc8390e47000000000,[0x395e6190490a000,0x28c2a12d07200c0,0x104ae2351031c00,0x41c241240f1c0a0,0x395a3310500ac00,0x320430a8f02b880,0x2a16151c69240c0,0x3982512c1023460,0x1048d2bcc8040e0,0x118240410e1b4a0,0x19d405a0892b0c0,0x119e36a0f00b800,0x2920640c4a0a400,0x2920638c4b0a400,0x28e0051d0922cc0,0x11c250410d23c60,0x1dc47990c0b440,0x99ea6a18201dc0,0x214603410b12820],[703,18,14,6,2,12863,1460,1064,33,1692,932,1336,1816,1952,9,820,1212,61,812,21,1328,57,699,316],[]),
(0x208e56c1d606e09394e27000000000,[0x391a628c500bc00,0x1904f0a4a6440e0,0x224ab428f0199e0,0x2a0260088e1c0e0,0x411c628c4f0a800,0x88ec299a801200,0x32061240ea02440],[8767,14,572,1560,6,2,1536,304,556,25,1420,699,552,9,17,1060,1312,812,33,1948,932,1932,29,12839,1940,808,1436,12855,1292,37,1972,1976,703,700],[0x260e6a96c7a0e6290620801ba08398])]

set_option maxRecDepth 9999 in
private def da_16_5 : Ds := [
(0x20f055c1ce061ca398e47000000000,[0x1c440accd1bca0,0x9c444007033ca0,0x1048f1b8f001900,0x20430a8ce2bc80,0x20cea8216128920,0x20cab41d4048a00,0xa06e2bcc712400],[8767,18,14,688,1548,6,2,699,684,21,1420,680,316,29,1436,932,1312,1560,1060,33,25,9,1920,1292,37,1840,703,1964],[0x260f7358a5a0e6290620801660a087,0x260e7b54c59d06290620801660c107]),
(0x255853c1f8054cc383e03000000000,[0x3a009088b01b8c0,0x2046813cb033400,0x310074046f140a0,0x18520388c524100,0x399002906914020,0x110e330520440a0,0xde45092d33161],[423,12863,292,1544,2,188,1060,695,29,952,21,564,1312,828,33,13,548,436,25,5,1080,688,9,17,1936,1800,1424,1564,1432,1832,1676,312,1920],[]),
(0x257053c1e6051cc38ce07000000000,[0x104c7020702bc80,0x1a40b430ca29c80,0x20d0c30122384a0,0x190cc44121288e0,0x19d704a18551880,0x121b001de6095c0,0x310f028c490a000,0x100c72b8900b500,0x19d682a8cc24120],[551,14,6,2,12863,560,1548,556,17,1060,695,552,1312,33,1420,828,25,29,1564,1840,952,21,1556,1432,804,9,1824,692,1712,316,1964],[]),
(0x24f055c1ce061ca398e07000000000,[0x214ec440c218520,0x394861a0500a400,0x4082501c6f240c0,0x1c440accd1bca0,0x298300244820ce0,0xa1a5798f003840,0x8a046a0ef33800],[551,18,14,6,2,12863,688,1548,21,684,680,1420,699,1060,1312,33,804,1560,25,932,29,1436,1292,1084,1712,1840,9,316],[]),
(0x273053c1f8019cc383e07000000000,[0x298801bceb12420,0x104a83386f040e0,0x3a029130d023860,0x291e730c500ac00,0x3150021c700a440,0x8887180b033500,0x298e243c700a800],[551,30,22,14,6,2,12863,1080,33,564,17,828,25,1308,1420,1940,9,1708,1832,703,1072,1428,1564,1820,1924,1300],[]),
(0x27605781dc013c8791e0f000000000,[0x188af238d00a000,0x299835a20a224e0,0x3082800cf02bc80,0x414c72304a0a400,0x1010d2bce909860,0x39503310500a400,0x29d416190b22400,0x3882800cd02b480,0x2918349a0b428e0,0x219805a0ea2c120,0x290491a201380c0,0x214cc42e0049d40,0x41c832c0c913020,0x418832c0090a840,0x4082700cd02b880],[703,18,10,6,2,688,1552,12859,684,1424,21,680,1296,12855,1568,1436,29,1080,25,1432,828,33,948,1312,679,1840,1920,37,13,1964,1960,444],[]),
(0x28f055c1ce061ca390e47000000000,[0x1c2512d0d23c60,0x4082301c8f340a0,0x18241310d2b860,0x291301996752180,0x320050a8501b880,0x1915029d8849960,0x82036a0ce13ce0],[703,18,14,6,2,688,1548,684,12859,1420,21,948,1436,1312,1060,12855,1832,29,33,25,1212,932,816,9,808,1840,1688,1976,37,1712,1964,316,1708],[]),
(0x24f0c5c3ce041c2398e87000000000,[0x90d199e5090e0,0x400450a8ee1bc80,0x3002511c901b500,0x1a4f02a8cb22180,0x28e093996220580,0x2219028d4659d20,0x9dd0415e410c00,0x21d303098128060,0xa003118b03b880,0xa1a571c0f140c0],[703,18,14,6,2,680,21,1080,1312,33,1712,1068,1564,1084,25,1560,940,1060,9,804,12863,29,37,1064,1832,1292,1588],[])]

set_option maxRecDepth 9999 in
private def da_17_0 : Ds := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0x20468100ea324a0,0x72daa624500bc00,0x41ee6b16a48401,0x45073148310401,0x6a9835a44f0b800],[62,58,54,50,46,42,38,2,6,10,14,18,22,26,30,33,65,5315],[0x8c1ee6b16a4a0e629062080000001ff,0x8bdcd62d4981cc520c4102000200201,0x8bdcd62d49818a41882041c00400203,0x8bdcd62d49814831040839800600207,0x8bdcd62d4981062081073140080020f,0x83dcd62d498a0e6290620800080021f,0x83dcd62d498a0e6290620800060023f,0x83dcd62d498a0e6290620800040027f,0x83dcd62d498a0e629062080002002ff,0x8b9ac5a93079cc520c4102000a00601,0x8b9ac5a930798a41882041c00c00603,0x8b9ac5a930794831040839800e00607,0x8b9ac5a93079062081073140100060f,0x8b58b5260f71cc520c4102001400e01,0x8b58b5260f718a41882041c01600e03,0x8b58b5260f714831040839801800e07,0x8b58b5260f710620810731401a00e0f,0x8c1ee6b16a49cc520c4102001c01e01,0x8c1ee6b16a498a41882041c01e01e03,0x8c1ee6b16a494831040839802001e07,0x8c1ee6b16a490620810731402201e0f,0x8c1ee6b16a49cc520c4102002403e01,0x8c1ee6b16a498a41882041c02603e03,0x8c1ee6b16a494831040839802803e07,0x8c1ee6b16a49cc520c4102002a07e01,0x8c1ee6b16a498a41882041c02c07e03,0x8c1ee6b16a49cc520c4102002e0fe01,0x8c1ee6b16a498a41882041c0300fe03,0x8c1ee6b16a49cc520c410200321fe01]),
(0x810001fe0ff87fc7fcffbffff000000000,[0x314f020c510a000,0x80467100ca2a480,0x2410938c4609400,0x300e48222328440],[323,54,50,46,42,38,1856,1084,26,22,18,14,10,6,2,2084,29,960,1952],[0x845ee6b16a4a0e62906208000a100ff,0x8c1ed62d49720e6290620800121020f]),
(0x818000fe0ff87fc7fcffbffff000000000,[0x29888188303c400,0x314f020c510a000,0x10607180ca2a480,0x20d093c04609400],[8515,2,6,10,14,18,22,832,1952,1948,54,50,46,42,38,451,1852,25],[0x845ee6b16a4a0e62906208000c1007f,0x8c1ed62d49720e6290620800341020f]),
(0x81c0007e0ff87fc7fcffbffff000000000,[0x208a8184113c0c0,0x290f030c510a000,0x20468100f0324a0,0x829835a44e0b400,0x2220619c5109400],[8643,2,6,10,14,18,704,1952,26,1944,30,54,50,46,42,38,579,1852,21],[0x845ee6b16a4a0e62906208000e1003f,0x8c1ed62d49718a441c620800361020f,0x8c1ec5a92e698a441c620800381060f,0x8c1ee6b16a498a441c6208003a10e0f]),
(0xc10001fe07f87fc7fcffbffff000000000,[0x314f020c510a000,0x80467100ca2a480,0x2410938c4609400,0x314671103144000],[323,58,1080,1952,50,46,42,38,1728,26,22,18,14,10,6,2,2084,29,960],[0x845ee6b16a4a0e629062080014100ff,0x8c1cd62d497a0e62906208003c1020f]),
(0x81e0003e0ff87fc7fcffbffff000000000,[0x20468100f1340a0,0x208080c4a33c0c0,0x20cd02c40811c20,0x6a9905a44f0b800,0x829835a44e0b400,0x45073148310401],[8771,54,50,46,42,38,30,26,22,1084,1940,14,10,6,2,2048,1856,65,707,17,8895,57,576],[0x8c1ed62d497148341cc208003e00227,0x8c1ed62d49720e62882020c04000263,0x8c1ed62d49720c520c4101c042002e1,0x845ee6b16a4a0e6290620800101001f,0x845cd62d4978c4101cc522001210201,0x845cd62d4978c41018a441c03410203,0x845cd62d4978c41020e629003610207,0x8c1ed62d4971cc5220620800441020f,0x845ec5a92e68c4101cc522003c10601,0x8c1ec5a92e68c41018a441c04610603,0x8c1ec5a92e68c41020e629004810607,0x8c1ec5a92e69cc52206208004a1060f,0x8c1ee6b16a49cc520c4102004c10e01,0x8c1ee6b16a48c41018a441c04e10e03,0x8c1ee6b16a48c41020e629005010e07,0x8c1ee6b16a49cc52206208005210e0f,0x8c1ee6b16a49cc520c4102005411e01,0x8c1ee6b16a48c41018a441c05611e03,0x8c1ee6b16a48c41020e629005811e07,0x8c1ee6b16a49cc520c4102005a13e01,0x8c1ee6b16a48c41018a441c05c13e03,0x8c1ee6b16a49cc520c4102005e17e01,0x8c1ee6b16a48c41018a441c06017e03]),
(0xc18000fe03f87fc7fcffbffff000000000,[0x29888188303c400,0x314f020c510a000,0x10607180ca2a480,0x20d093c04609400],[451,58,1080,1952,50,46,42,38,30,1948,1728,22,18,14,10,6,2,832,25],[0x845ee6b16a4a0e6290620800161007f,0x845cd62d497a0e6290620800461020f]),
(0xc1c0007e01f87fc7fcffbffff000000000,[0x20c110a20629c40,0x290f030c510a000,0x20468100f0324a0,0x8046c1016551120,0x940720d1134040],[579,58,1080,1952,50,46,42,38,30,26,1944,12739,18,14,10,6,2,704,61,21,5303],[0x845ee6b16a4a0e6290620800181003f,0x845cd62d49798a441c620800481020f,0x8c1ee5a92d618a441c620800621060f,0x8c1ee6b16a498a441c6208006610e0f]),
(0xc1e0003e00f87fc7fcffbffff000000000,[0x208080c4a33c0c0,0x41cc42c40f1b840,0x20468100f1340a0,0x2986f23a2038500,0x20cd02c40811c20,0x6a9905a44f0b800],[12867,30,26,22,1084,1940,14,10,6,2,58,50,46,42,38,707,1080,1728,61,33,2048,65,8895,576,17],[0x8c1cd62d497948341cc208006400227,0x8c1cd62d497a0c520c4101c068002e1,0x8c1ee5a92d6148341cc208006a00627,0x8c1ee5a92d620c520c4101c06c006e1,0x8c1ee62d4969cc52206208006e0420f,0x8c1ee62d496948341cc208007004227,0x8c1ee62d496a0e62882020c07204263,0x8c1ee62d496a0c520c4101c074042e1,0x845ee6b16a4a0e62906208001a1001f,0x845cd62d4978c41020e629003810207,0x845cd62d4978c41020e629004a1020f,0x845ac5a92f70c41020e629006210607,0x8c1ee5a92d61cc52206208007e1060f,0x8c1ee6b16a48c41020e629008010e07,0x8c1ee6b16a49cc52206208008210e0f,0x8c1cd7b16a48c41020e629008411e07,0x8c1cd7b16a49cc52206208008611e0f]),
(0xa00f820007f87c07fcffbffff000000000,[0x2a1e33105009c00,0x188ef304b122000,0x414e3310510c000,0x8cd245e819c20,0x110b109cc800de0,0x398300448228d00],[319,12867,956,26,1824,22,18,12479,46,42,38,10,6,2,707,13,53,2064,57,1720],[0x8c1ee6ad49620a419cc208007608217,0x8c1ee6ad49620e62906208007808233,0x8c1ee6ad49620e520c4101807a08271,0x8c1ee6ad49620e62906208007c082f0]),
(0xe10001fe07f83fc7fcffbffff000000000,[0x314f020c510a000,0x80467100ca2a480,0x2410938c4609400,0x300e48222328440],[323,58,54,1076,1952,46,42,38,1600,26,22,18,14,10,6,2,2084,29,960,61],[0x6456a4c1ee6a0e62906208001c100ff,0x8456a4b9ac7a062080e629004c1020f]),
(0xe18000fe03f81fc7fcffbffff000000000,[0x29888188303c400,0x314f020c510a000,0x10607180ca2a480,0x20d093c04609400],[451,58,54,1076,1952,46,42,38,30,1948,1600,22,18,14,10,6,2,832,25],[0x6456a4c1ee6a0e62906208001e1007f,0x8456a4b9ac7a0e62906208004e1020f]),
(0xe1c0007e01f80fc7fcffbffff000000000,[0x20c110a20629c40,0x290f030c510a000,0x20468100f0324a0,0x8046c1016551120,0x20c26280f144040],[579,58,54,1076,1952,46,42,38,30,26,18,14,10,6,2,1944,704,2084,61,21,5299],[0x6456a4c1ee6a0e6290620800201003f,0x8456a4b9ac798a441c620800501020f,0x8456a4b58f718a441c620800801060f,0x8c1cd63d6a498a441c6208008e10e0f]),
(0xe1e0003e00f807c7fcffbffff000000000,[0x2a0c401c6e0b440,0x41ca23442f23860,0x20468100f1340a0,0x399a34144f0b800,0x7b9484b4ec32ca0],[707,58,54,46,42,38,30,26,22,1076,1940,14,10,6,2,61,16963,33,65,576,8895,17],[0x8c1cd62d497948341cc208008800227,0x8c1cd62d497a0c520c4101c08a002e1,0x8c16a4bdcd6148341cc208008c00627,0x8c1cd63d6a4948341cc208009000e27,0x8c1ac7ad49720c520c4101c092022e1,0x6456a4c1ee6a0e6290620800221001f,0x8456a4b9ac78c41020e629003a10207,0x8456a4b9ac78c41020e62900521020f,0x8456a4b58f70c41020e629006610607,0x8456a4b58f70c41020e62900821060f,0x8456a4bdcd60c41020e629008e10e07,0x8c1cd63d6a49cc52206208009410e0f,0x8c1ee6b16a48c41020e629009611e07,0x8c1ee6b16a49cc52206208009811e0f]),
(0x1f0003fe0ff87fc3fc7f9feff000000000,[0x28223820e609040,0x80467100ce2b480,0x314f020c510a000,0x2410d38c4609400],[323,58,54,1984,1072,1068,38,1060,1312,26,22,18,14,10,6,2,1568,46,29,960],[0x6c60f7316a4a0e629062080024100ff,0x845cd7b16a4a062080e62900541200f]),
(0x1f8003fe0ff87fc1fc3f8fe7f000000000,[0x208c71943104100,0x2221111c61300a0,0x20d0d3c04609400,0x10607180ce2b480],[451,58,54,46,42,38,1060,1568,30,22,18,14,10,6,2,1564,832,25,5311],[0x6c60f7316a4a0e6290620800261007f,0x845cd7b16a4a0e6290620800561200f]),
(0x1fc003fe0ff87fc0fc1f87e3f000000000,[0x208110a20619ca0,0x290f030c510a000,0x20468100f0334a0,0x18448010f1340a0],[579,58,54,46,42,38,1060,1568,30,26,18,14,10,6,2,1560,704,49,20931,21,5311],[0x6c60f7316a4a0e6290620800281003f,0x845cd7b16a498a441c620800581200f,0x845ee6b16a498a441c620800841600f,0x845ee6b16a498a441c620800961e00f]),
(0x1fe003fe0ff87fc07c0f83e1f000000000,[0x41cc2280690a880,0x41cac3452351160,0x20468100f1340a0,0x5a9a8624ef338a0,0x5b1478a50f2b8c0,0x320aa3a62060960],[707,58,54,46,42,38,1060,1568,30,26,22,14,10,6,2,49,1556,8883,65,33,1984],[0x845ee6b16a48c41020e62900861600f,0x845ee6b16a48c41020e62900981e00f]),
(0x3f0003fe0ff83fc3fc7f9feff000000000,[0x314f020c510a000,0x2410e38c4609400,0x80467100cf2b880,0x300e48222328440],[323,58,1984,1076,1072,1696,1068,50,1064,46,1060,42,38,26,22,18,14,10,6,2,53,960,29,24771],[0x7460f6b16a4a0e62906208002a100ff,0x845cf6b16a4a062080e629005a1400f]),
(0x3f8003fe0ff81fc1fc3f8fe7f000000000,[0x19448218110c0e0,0x20d0e3c04609400,0x314f020c510a000,0x10607180cf2b880],[451,58,50,46,42,38,1060,1696,30,22,18,14,10,6,2,1692,832,25,5311],[0x7460f6b16a4a0e62906208002c1007f,0x845cf6b16a4a0e62906208005c1400f]),
(0x3fc003fe0ff80fc0fc1f87e3f000000000,[0x110d13c10128060,0x635514acee33d00,0x3202d11d2458d40,0x188a701031440c0],[579,58,50,46,42,38,1060,1696,30,26,18,14,10,6,2,1688,704,53,25027],[]),
(0x7f0003fe07f83fc3fc7f9feff000000000,[0x314f020c510a000,0x2410f38c4609400,0x300e48222328440],[323,54,50,46,42,38,1060,1824,26,22,18,14,10,6,2,57,960,29,5311],[0x7c60e6b16a4a0e62906208002e100ff,0x845ee6b16a4a062080e629005e1800f]),
(0x7f8003fe03f81fc1fc3f8fe7f000000000,[0x3088019430444e0,0x20d0f3c04609400,0x314f020c510a000],[451,54,50,46,42,38,1060,1824,30,22,18,14,10,6,2,1820,832,25,5311],[0x7c60e6b16a4a0e6290620800301007f,0x845ee6b16a4a0e6290620800601800f]),
(0x7fc003fe01f80fc0fc1f87e3f000000000,[0x114f13410018480,0x7310f3b5464c560,0x400e40886c32ca0,0x104708d10344a0],[579,54,50,46,42,38,1060,1824,30,26,33,1816,18,14,10,6,2,57,704],[])]

set_option maxRecDepth 9999 in
private def da_17_1 : Ds := [
(0xff0001fe07f83fc3fc7f9feff000000000,[0x96023cc3741a1,0x19e08304b110080],[323,58,54,50,46,42,38,1060,1952,29,26,960,22,33,18,14,10,61,6,2],[0x845ee6b16a4a0e629062080032100ff]),
(0xff8000fe03f81fc1fc3f8fe7f000000000,[0x96023cc3741a1,0x45ee6b16a4a0e1,0x280311120819cc0],[451,58,54,50,46,42,38,1060,1952,33,30,25,22,18,832,14,10,6,61,2,1180],[]),
(0xa00f830003f87c07fcffbffff000000000,[0x2a1e321c5009800,0x321e7088832c400,0x19411218e113d00,0x1a1f131c4509000,0x414e3310510c000,0x988700cb143c40,0x3122f414470c060],[447,12867,46,42,38,30,1080,1820,12607,22,18,10,6,2,2064,1596,13,707,57,53,828],[0x8c1ee6ad49618a41a0e208009a08217,0x8c1ee6ad4961cc82906208009c08233,0x8c1ee6ad4961cc520c4102009e08271]),
(0xa00f80e00c787c07fcffbffff000000000,[0x115e4098e344400,0x188af220f109800,0x18824020cf3c4a0,0x18911384a033c80,0x41c31019e419440,0x41c813145104060,0x96023cc3741a1],[575,12867,46,42,38,30,1084,1816,18,10,6,2,436,1664,22,1808,12735,824,13,1600,8887,53,707,1856],[0x8c1ee6ad49620e520cc20800a008287,0x8c1ee6ad49620e2080c520c0a208383]),
(0xb00f80e00c787c07c0ffbffff000000000,[0x188c72bc910a000,0x188af2051139800,0x8c06408912bce0,0x38c440050c33ca0,0x3208029c7014420,0x10471019e539100,0x10c040c4ec2b4c0,0xced44445099e0,0x818869de91a840],[575,50,8887,42,38,30,1084,22,18,1808,10,6,2,432,2076,1720,12735,1664,53,832,13,16963,707],[0x8c1ee62d496a0e520cc20800a408287]),
(0x8e0f80e00c787fc7fcf83e1f0000000000,[0x38c440050933ca0,0x10c2a045e659520,0x11d061840f2c480,0x414e3310510c000,0x105f100d674a140,0x7844c1812752160,0x10c080c4ea32ca0],[575,50,42,38,8879,30,1084,420,10,6,2,22,18,1808,45,12735,1416,13,1856,707],[]),
(0x2107827006383e07fcffbffff000000000,[0x38cc02143144040,0x1c480988f2c460,0x31c24140111bca0,0x3903011a2828060,0x888d2bd0601e20,0x395e3310510c000,0x20ce83441011420,0x3888f1c4c809400,0x39430044c820860,0x104e43450f28060,0x4af21a233a040,0x384c50446f40880,0x199cb8014461520,0x45073148310401],[8771,8767,46,42,38,26,18,14,704,6,2,1664,316,1804,2072,21,1920,57,707,65,1696,2060,1944,960,61,2108,1592,29,49,703,9],[0x8c1ee6ad49620a438c460800a60021b,0x8c1ee6ad49620e6188a40800a80024b,0x8be0d72d49620e6204031140a800259,0x8c1ee6ad49620a4188e10180aa002c9,0x8c1ee6ad49620e61040520c0b200343,0x845ee62d4969c86189010140ae00349,0x8be0d72d49620e6290620800b200358,0x83e2c72d4969c83104062a00ac003c1,0x845ee62d4969c83315020800ac003c8,0x7460f6b16a4a0e629062080070180c0,0x7c60d62d49718e81040520c07a18240,0x7c60d62d49720e61040520c09e182c0,0x8c1ee6b16a4a0e6290620800bc18640,0x8c1ee6b16a4a0e6290620800be186c0,0x8c1ee6b16a4a0e6290620800c018e40,0x8c1ee6b16a4a0e6290620800c218ec0,0x8c1ee6b16a4a0e6290620800c419e40,0x8c1ee6b16a4a0e6290620800c619ec0]),
(0x207883c000f861c7fcffbffff000000000,[0x8e051110f3c400,0x10471240c043ce0,0x219e7194510b400,0x121e509c911c000,0x9063c461240a0,0x41a03394510b800,0x1de81c08a12420,0x408702c4e409800,0x104861c4ef400a0,0x38826044b022060,0x45073148310401,0x208081c4ef284c0],[8771,8767,46,42,38,30,22,14,6,2,320,1684,824,1820,2048,1932,9,1812,703,61,572,1920,1676,1088,2076,65,5299,49,33],[0x8c1ee6ad49618a8390620800ac00227,0x8c1ee6ad4960c48398a40800ae0022b,0x8c1ee6ad4961cc520c480800b000263,0x7c60d62d4971101018a71880a80028b,0x845ee62d4969d03104052180a600299,0x7c60d62d4971905384041880ae002a3,0x8c1ee6ad49620e6290610080b4002a9,0x8c1ee6ad49620e6290620800b6002b8,0x8c1ee6ad49620e4198a20800b8002e8,0x83e2c72d496840311d052180a600389,0x8c1ee6ad49620e6290620800ba00398,0x83e2c72d49690672a0c20800b6003a8,0x7460f6b16a4a0e62906208007218007,0x7c60d62d4970c410148732007818201,0x7c60d62d4970c410148839809c18203,0x7c60d62d49718a41a0e20800a218207,0x8c1ee6b16a49cc520c410200ca18601,0x8c1ee6b16a49cc520c480800cc18603,0x8c1ee6b16a4a0e6290620800ce18607,0x8c1ee6b16a49cc520c410200d018e01,0x8c1ee6b16a49cc520c480800d218e03,0x8c1ee6b16a4a0e6290620800d418e07,0x8c1ee6b16a49cc520c410200d619e01,0x8c1ee6b16a49cc520c480800d819e03,0x8c1ee6b16a4a0e6290620800da19e07]),
(0x20f082e0047843c7fcffbffff000000000,[0x100b03222719020,0x38468100d12bc80,0x10cb033d070c400,0x188cf2c0f10a000,0x40467100d12c080,0x10627180d02bc80,0x102251850f340e0,0x41ec5a92310401,0x45073148310401],[8771,8767,46,42,38,22,18,824,1808,10,6,2,448,1680,2048,1920,13,1856,707,65,1824,61,1948,956,1088,5299,49,703,25],[0x7c22c6ad49718a41a0e20800b200217,0x8c1ee6ad49620e520c410180c800271,0x845ee62d496a0a720c410180b8002b1,0x83e2c72d496950720c410180b800331,0x7c22c6ad4971cc4194410200b600391,0x8c1ee6ad49620e6290620800dc003b0,0x7460f6b16a4a0e6290620800741800f,0x7c22c6ad4971cc2080a41a007618201,0x7c22c6ad49720e20808331409a18203,0x7c22c6ad4971cc20810520c0a018207,0x8c1ee6ad49620e6290620800e41820f,0x7c22d7292c59cc2080a41a00de18601,0x8c1ee6b16a4a0e2080c520c0e818603,0x8c1ee6b16a4a0e520cc20800ea18607,0x8c1ee6b16a4a0e6290620800ec1860f,0x8c1ee6b16a4a0e520c410180ee18e01,0x8c1ee6b16a4a0e2080c520c0f018e03,0x8c1ee6b16a4a0e520cc20800f218e07,0x8c1ee6b16a4a0e6290620800f418e0f,0x8c1ee6b16a4a0e520c410180f619e01,0x8c1ee6b16a4a0e2080c520c0f819e03,0x8c1ee6b16a4a0e520cc20800fa19e07]),
(0xc00f62000f803fc3fcffbffff000000000,[0x2a1e33105009c00,0x384c87948314400,0x398822c5e80c060,0x414e3310510c000,0x8ce245e819c20,0x398300448228d00],[319,12867,1076,1468,42,38,1072,26,22,18,10,6,2,2064,13,1696,707,57,50,956],[0x8c1ee62d496a0a419cc20800de08217,0x83e2e5258b6a020188e62900ca08233,0x83e2e5258b698e2080a41a00bc08271,0x8c1ee62d496a0e6290620800e0082f0]),
(0xa00f81e008787c07fcffbffff000000000,[0x31c701122128100,0x40446180ef2c480,0x398a32441013820,0x414e3310510c000,0x188af2450709800,0x180af221a709840,0x188080c48d3bcc0,0x218100c50238ca0,0x31c7003901208a0,0x10224184ed2bcc0,0x45073148310401],[12867,26,22,18,10,6,2,436,1664,46,42,38,707,952,1808,1952,1844,1088,57,61,29,1596,12863,49,13,703,65,1724],[0x8c1ee6ad49620a419cc20800e200217,0x8be0d72d49620c2080a419c0e200271,0x8c1ee6b16a4a0a419cc20800e600617,0x8be0d7316a4a0c2080a419c0e600671,0x8c1ee6ad49620a419cc20800fc02217,0x8be0d72d49620c2080a419c0fc04271,0x7c22c6ad4972062080e62900e408307,0x7c60d62d49720e6290620800e410370,0x7460f6b16a4a0e62906208006e18100,0x7c60d62d4972062080e629007c18300,0x7c60e6a92c5a062080e62900e018700,0x8c1ee6b16a4a0e6290620800fe18f00,0x8c1ee6b16a4a0e62906208010019f00]),
(0xb180801e0f801fc1fcffbffff000000000,[0x2a20321c4f09800,0x118312220019ca0,0x1191008c072c480,0x414e3310510bc00,0x308312900819e00,0x188ae346070a000,0x29c2f0448230d00],[451,12863,50,1072,30,1692,16707,42,38,22,18,10,6,2,1936,53,832,703,57,13],[0x845ee5258b6906629d020800e810217,0x845ee5258b68408188e62900cc10233,0x845ee5258b69cc2080a41a00be10271]),
(0xb070801e0f8063c63cffbffff000000000,[0x8ca73408204500,0x408b020c263c400,0x10cf101a0509100,0x39a04194510a000,0x184d0208053c500,0x38406408712c080,0x314823a0710bc00,0x96023cc3741a1],[579,12863,50,816,22,18,1680,42,38,30,10,6,2,440,1792,16835,53,1472,13,1724,703,1088,57,8891],[0x845ee5258b698e20810520c0ea10287,0x845ee5258b69062081073140ce10383]),
(0xb00f81e008787c07c0ffbffff000000000,[0x399012441011460,0xa04600cf123ca0,0x10c260448f434e0,0x414e3310510c000,0x10628180cc3b4a0,0x44620cac3b500,0x1808f2c50709840,0x180af3b10411820,0x29c30121c020cc0,0x398a32441013820,0x8188691e912860],[12863,26,22,18,952,1808,10,6,2,50,42,38,432,707,1664,53,13,1952,1840,1468,65,29,1856,16963,703,61,1724],[0x8c1ee62d496a0a419cc208010200217,0x8c1ee62d496a0e520c4101810400271,0x8c1ee62daa4a0e520c4101810600671,0x8c1ee6b1495a0a419cc208010801217,0x8c1ee62d496a0e520c4101810a04271,0x8c1ee62d496a062080e629010c08307,0x8c1ee62daa4a062080e629010e08707,0x7c60d5258b720e6290620800ec10370]),
(0x8f0081e008787fc7fc7f9feff000000000,[0x188af2410709800,0x314318206039040,0x40467100d12bc80,0x1c104044c1114e0,0x40c8f2c40709840,0x2144e0c60838cc0],[323,12863,1068,1728,50,1064,1060,26,22,18,10,6,2,2096,1952,703,1440,42,29,38,45,57,448,1920],[0x845ee6356a4a0e6290620800fe1100f,0x845ee6356a498a41a0e20800c011017,0x845ee6356a4a0e6290201880d011033,0x845ee6356a4990520c4101c0ee11071]),
(0x8f80801e0f807fc7fc3f8fe7f000000000,[0x2a20321c4f09800,0x18891004a7820c0,0x118e0440232c480,0x418832c4070bc40,0x414e3310510bc00,0x88ee4422501060,0x4140f0c483388c0],[451,12863,50,42,38,1060,1440,22,18,10,6,2,1436,832,13,1936,57,703],[0x7c60d6396a490662a0e20800f011017,0x845ee6356a48408188e62900d211033,0x845ee6356a49cc2080a41a00c211071]),
(0x8e70801e0f807fc7fcc7b1f8f000000000,[0x104f101a0419500,0x408b020c263c400,0x39a04194510a000,0x180ee4460611420,0x290e24440f09860,0xd063b8a20c080,0x31ca1410111bc40,0x11d06184102c480],[579,12863,50,42,38,804,1432,30,18,22,10,6,2,440,1792,1424,1948,1828,57,45,1088,1468,703,2096,13],[0x7c60d6396a49902080e520c0f211087,0x845ee6356a49062081073140d411183]),
(0x8e0f81e008787fc7fcf83e1f0000000000,[0x40caf2440711820,0x1882a045e759920,0x88ef3250501060,0x3145019221400e0,0x8c4b8814849de0,0x414e3310510c000,0x545e35a40c0b440,0x314510406e39100,0x7814c4a16110da0,0x10148591ed0b060,0x8148591ec12460],[12863,26,22,18,952,1808,10,6,2,50,42,38,420,707,1408,45,1828,1952,13,65,1724,1856,8879,61,1084,57],[0x8c1ee6b16a4a0a419cc208011001017,0x8c1ee6b16a4a062080e629011209107,0x7c60d6396a4a0e6290620800f411170]),
(0x9f0081e008787fc3fc7f9feff000000000,[0x188af2410709800,0x114c8810070c460,0x98e010c88844a0,0x40467100d12bc80,0x3142e1460820ce0,0x308e01a20524420],[323,12863,1072,1728,1068,38,1060,1312,26,22,18,6,10,2,1920,703,1568,46,29,448,57],[0x845ee6b16a4a0e6290620801001200f,0x845ee6b16a498a41a0e20800c412017,0x845ee6b16a4a0e6290201880d612033,0x845ee6b16a4990520c4101c0f612071]),
(0x9f80801e0f807fc1fc3f8fe7f000000000,[0x2a20321c4f09800,0x3142710c9004500,0x1220419cb109800,0x31620390281bc40,0x2988041c4f0c460,0x8ce2c6070a060,0x31411209013c060],[451,12863,46,42,38,1060,1568,22,18,10,6,2,13,832,1564,703,57,1936],[0x845ee6b16a4906629d020800f812017,0x845ee6b16a48408188e62900d812033,0x845ee6b16a49cc2080a41a00c612071]),
(0x9e70801e0f807fc63cc7b1f8f000000000,[0x19a04094e244400,0x29100398510bc60,0x41cb0244061bc40,0x8106188902c4e0,0x188b0220f109800,0x10cb0204f141800,0x140a391eb30441],[579,12863,46,42,38,804,1560,30,18,22,10,6,2,440,1792,1552,49,25,1948,1088,13,1596,703,8891],[0x845ee6b16a498e20810520c0fa12087,0x845ee6b16a49062081073140da12183])]

set_option maxRecDepth 9999 in
private def da_17_2 : Ds := [
(0x9e0f81e008787fc7c0f83e1f0000000000,[0x1048f2c40619d00,0x1bc0a0c52860960,0x188072050a324a0,0x188090c58651d60,0x414e3310510c000,0x45ec5a92310401,0x3983114064438a0,0xdac789415a120,0x10168611e90b460,0x4b06e7b62250560],[12863,26,22,18,952,1808,10,6,2,46,42,38,420,707,1536,13,49,1952,1828,1084,8883,1856],[]),
(0xbf0081e008783fc3fc7f9feff000000000,[0x188af2410709800,0x31c442807044420,0x40467100d12bc80],[323,12863,1076,1696,1072,42,38,1060,50,46,29,26,22,33,18,952,703,448,10,6,1920],[]),
(0xbf80801e0f801fc1fc3f8fe7f000000000,[0x2a20321c4f09800,0x414e3310510bc00,0x104ce29e0819000,0x314f14402418040],[451,12863,50,46,42,38,1060,1696,33,1,30,828,22,18,1936,25,703,53,832,13],[]),
(0xbe70801e0f8063c63cc7b1f8f000000000,[0x39604198510a000,0x8ce5438c024040,0x524ae236265bd80,0x1050401cd12c060,0x45ed62d4931481],[579,12863,50,46,42,38,804,1688,25,22,18,1680,1084,30,1948,10,6,2,53,440,1792,13,33,1856,9015,1088],[]),
(0x860fc0e00c7863c7fcffbe1f0000000000,[0x104b123cc041c60,0x188af220f109800,0x188060c4ea2a480,0x399e4194510a000,0x1a12f31c4509000,0x188a833c803c420,0x29d002187114020,0x810938de511220,0x3d2851c4b0b060,0x82a38d664a1e0],[575,54,820,1816,46,38,30,22,18,1808,10,6,2,420,8875,2076,1280,41,1332,1084,13,16831,57,1828,1856,65,16963,707],[0x8c1ec5b9aa4a0e520cc208011408887]),
(0x4107627007c031c31cffbffff000000000,[0x395e3310510c000,0x28e264404d3b080,0x888e2bd0601e20,0x28d1001d8130880,0x31c24140111bca0,0x2222628c4d0b000,0x384af41a2410c00,0x20ccc3a20228220,0x2144c0c1071c4c0,0x104ee321e488c00,0x20ce83441011420,0x291071c40d13020,0x19521820ec234c0,0x414871c40d13020,0x414871c40d33040],[8771,12863,26,18,14,704,6,2,1792,50,688,1676,42,38,2072,21,53,703,316,65,1696,1944,1984,2064,960,61,1840,29,707,9],[0x8c1ee62d496a0a4188e1018116002c9,0x8c1ee62d496a0e61040520c11800343,0x8c1ee62d496a0e62906208011a00358,0x8c1ee62d496a0c51040419c11c003c1,0x83e2e5258b69d061040520c0e610278,0x6c5ec7416a49cc8290620800fc11078]),
(0x8e0f60e00ff863c63cf83e1f0000000000,[0x8ca733c8204500,0x188c92bc8809c00,0x1002a1be275a120,0x38c440050933ca0,0x7804e185275a140,0x21cc02a0510c060,0x1be2a1012809d60,0x10465044e932880],[575,50,816,1688,42,38,30,22,18,1680,10,6,2,420,8879,13,1408,45,25,707,1856],[]),
(0x40f062e0087823c23cffbffff000000000,[0x188d02bd1109c00,0x312202a04d0b060,0x8d87100a834080,0x19c25100d123d00,0x188080c48f3c0c0,0x41a078942c13460,0x188cf2c0f10a000,0x290c08a06d3b040,0x40467100d12c080,0x18627100d02bc80],[8771,12863,22,18,824,1808,10,6,2,50,816,42,38,1680,25,2048,53,1820,2096,65,703,444,1852,1088,57,61,13,707,33],[0x845ed62d49714c41a0e208011a00217,0x8c1ee62d496a0e520c4101811e00271,0x8c1ee62d496a0e620c4101412000331,0x8c1ee62d496a0e629062080122003b0,0x7c22d5258b71cc20810520c0e610307,0x7c60e6b16a4a0e6290620800921800f,0x7c60d62d49718e20810520c0a418207,0x7c60d62d4971d062906208010c1820f,0x7c60d525cc598e20810520c11418607,0x8c1ee62daa4a0e6290620801281860f,0x8c1ee6b16a4a0e520cc208012a18e07,0x8c1ee6b16a4a0e62906208012c18e0f]),
(0x707c270063831c7fcff9f0f8000000000,[0x411261944e0b400,0x38c3011a202a080,0x40023134e9228a0,0xa226100ea224a0,0x6b9656220922860,0x28e20820ed33880,0xa226100aa22460,0x28e264404e3b480,0x102237a0ca3a420,0x41461244ee13400,0x822643caa3a440,0x2222628c4e0b400,0x12025044c922860,0x62d464a1ee0b400,0x414871c40e33440],[12867,26,18,14,6,2,296,1280,54,46,38,692,703,1804,21,41,1944,1312,61,1828,65,57,1824,1060,1332,9,12863,1340,707,29],[0x8c1ec5b9aa4a0a4188e1018124008c9,0x8c1ec5b9aa4a0e61040520c12600943,0x8be0a4b9ac5a0e62906208012600958,0x8c1ea4b9ac5a0e61040520c12e00b43,0x8c1ee6b16a4a0a4188e1018134018c9,0x8be0c5b9aa4a0e62906208012e02958,0x7c60c5a92d719071040520c10a08247,0x7c60c5b5ca499071040520c10608847,0x7c22a4b5cc599072906208010610878,0x7c22d7292c599072906208010a12078]),
(0x6f0c2e0047823c7fcffa1f0f000000000,[0x29881444ee1b440,0x188b033d0704420,0x219c369e29428a0,0x314e82344a0a400,0x188080c4b033ce0,0x40467100d12c080,0x399e88944a1a420,0x4c5c76a8ac22cc0,0x41a008942d1b840,0x10c080c49033ca0,0x215235222d338e0,0x10c24045102bcc0,0x2993122141701a0,0x38468100d12bc80,0x238e853569618a0,0x4a9c76922c32ca0],[12867,22,18,1168,804,10,6,2,54,46,38,8891,820,25,1808,1920,57,1308,2100,932,707,448,41,1824,1956,65,61,29,33],[0x8c1ec5b9aa4a0e4198a208013000817,0x8c1ec5b9aa4a0e520c4101813200871,0x8c1ec5b9aa4a0e629062080136009b0,0x8c1ea4b9ac5a0e520c4101813800a71,0x8c1ee6b16a4a0e520c4101813a01871,0x8c1ee6a92c5a0e520c4101813c02271,0x8be0c5b9aa49d0520c4101813802871,0x7c22a4b5cc5a0e62906208010e1880f,0x8c1ee6b16a4a0e62906208013e1980f]),
(0x300fc1e008784007c0ffbffff000000000,[0x118e408c112a1a0,0x35073148310401,0x9c801350534460,0x40467100d12bc80,0x414e3310510c000,0xb5e5610491a800,0x188280448f3b0c0],[311,12867,1984,948,26,22,18,42,38,1460,10,6,2,436,1700,707,1920,13,2064,1472,49],[0x8c1ee6b1495a0a419cc208014002217,0x8be0c6b9495a0c2080a419c14002271]),
(0x3107c27006383003e0ffbffff000000000,[0x110cd0947141c00,0x219a728c4e0a000,0x104ed3307143c00,0x14871051133460,0x290ed338311c100,0x394c11c40414100,0x19110044c2284e0,0x35073148310401,0x28c30044c23a080,0x80ec2b62441840,0x104af230ed8a000,0x191a74404e2a4c0,0x81a743c6c32440],[439,12867,308,6,2,42,38,26,18,14,692,703,12599,1920,9,1856,2060,61,2072,1596,1460,960,29,65,57,33],[0x8c1ee6b1495a0a438c460801420221b,0x845ee6ad4961d062906208014002247,0x8c1ee6b1495a0e6188a40801460224b,0x8be0c6b9495a0e62040311414602259,0x83e2b6b94961d061040520c14002278,0x8c1ee6b1495a0e6188a101014a02349]),
(0x4887a08f08003fc6e0bc3ffff000000000,[0x221c728c5009800,0x1040e414e41c4c0,0x2903013cc71c500,0x221c628c4f09c00,0x28e27410500bcc0,0x410e628c510bc00,0x100a331e21221c0,0x28c0f344e220500,0x410c728c510c000,0x2922640c500bc00,0x10408744ab330e0,0x414672443033c40,0x105c8044cc22ca0,0x2a061244cf140e0],[315,12867,696,18,1696,14,38,6,2,304,707,1536,9,2060,45,1932,1828,49,2096,1076,29,1336],[0x8c1ee6b16a4a0e620ca20801440420f,0x8c1ee6b16a4a0e6188a40801480424b,0x8c1ee6b16a4a0e62906208014c04278,0x8be0e6ad8a4a0c7188a40801480428b,0x8be0e6ad8a4a0c72906208014c042b8,0x8c1ee6b16a4a0e61040520c14e042c3]),
(0x3078c3c000f801c61cffbffff000000000,[0x410430b4062c4e0,0x8e051110f3c400,0x1a0110b44639480,0x3a02d138912c0c0,0x219e7194510b000,0x68dc43b109328a0,0x41a03394510b800,0x80ef4446611480,0x38824044a81c0c0,0x2990c38e2168080,0x100d02bd0408e20,0x29d816a06933880,0x291c068d0c3a4c0,0x890f30e2721400,0x104e604468240a0],[567,12867,564,14,42,38,30,22,6,2,1076,12727,703,1932,1856,2076,1596,25,824,2052,560,9,1472,1556,1692,1924,33,49,1460],[0x845ee6ad4960c454188708014a0222b,0x8c1ee6b14959cc520c4808015002263,0x7c60c6ad4971101018a71881460228b,0x845ee6ad4961d031040521814202299,0x7c22b6b149718a44040718814a022a3,0x8c1ee6b1495a0e629061008156022a9,0x8c1ee6b1495a0e4198a2080158022e8,0x83e2b6b9496040311d0521814202389,0x8c1ee6b1495a0e62906208015a02398]),
(0x30f0c2e0047803c43cffbffff000000000,[0x188d02bd1109c00,0x188cf2c0f10a000,0x414e3310510b400,0x188080c48f3c0c0,0x18627100d02bc80,0x315072304e0b400,0x38468100d12bc80,0x40467100d12c080,0x299a32440c3b900,0x100f02450609460,0x398a32440d13020,0x320812c4ed13860,0x888f2c0e81b800,0x2a2273102d13860,0x219216950e3b000],[12867,22,18,1552,816,10,6,2,42,38,703,824,1808,25,1564,1824,1088,2104,1076,53,1468,12863,57,956,1968,1920,49,695,948,29,65,61,13,448,33,1460],[0x8c1ee6b1495a0e4198a208015200217,0x8c1ee6b1495a0e520c4101815400271,0x7c22d5b1ca498a41a0e208012e00617,0x7c60c5b5ca49cc520c4102013800671,0x845ee6ad49620c520c4101c13c01271,0x8c1ee6b1495a0e520c4101815c02271,0x7c60c6ad49718e20810520c14002287,0x845ee6ad49620a720c41018158022b1,0x7c22b6b14971cc20810520c14002307,0x83e2b6b9496150720c4101815802331,0x8c1ee6b1495a0e62906208015e023b0,0x83e2b6b9496190520c4101c13c04271,0x8c1ee6b16a4a0e520c4101816005071,0x7c60d62d49718e20810520c10808287,0x7c22b6354971cc20810520c10810307]),
(0x4833a01f08003fc7c0e63ffff000000000,[0x1b90511c9009800,0x3946e0989112000,0x2b90321c4f09800,0x288d1080e871060,0x3a0862c02f1c440,0x389ee40cd1240a0,0x2902603c4b3c500,0x188cc3c5d00a000,0x7118512c6a0a400,0x1a0e5344020c080,0x1a0403449029c20,0x715860106b12420,0x18491119053b800,0x70d66008ac22420,0x1cc42844874460],[315,12867,952,26,1696,38,18,10,2,700,2072,707,1944,21,1936,1076,5,1336,2056],[0x7c60e6ad2a62062298e408014804217,0x8c1ee6b16a4a0e6290620801620423c,0x8c1ee6b16a4a0e62906208016404255,0x8c1ee6b16a4a0e6290620801660425c,0x8be0e6ad8a4a0e6188a408016604274,0x8c1ee6b16a4a0e629062080168042c3,0x8c1ee6b16a4a062080e629016a042c5,0x8be0e6ad8a4a0623982029016a042d1,0x83e2e6a58a5a062218e508016c042d4]),
(0x4878a08f08003fc6e0c3bffff000000000,[0x388901b90609400,0x208ce284f11a000,0x8d1094e871060,0x221c628c4f09c00,0x41603390510bc00,0x11d850a1d1040c0,0x290c2744e30ac00,0x39073148310401,0x20d01c4e409440,0x28c0f344e220500,0x104ac43a2331c00,0x298eb045c222060,0x7118530c4b0a400,0x7182402ce91b0a0],[315,12867,952,1696,38,18,14,6,2,700,707,2076,21,1932,1076,1948,1336,25],[0x7c60e6ad2a620e430c450801660421b,0x845ee6b12a5a0e62906208014c04287,0x8c1ee6b16a4a0e6188a408016c0428b,0x8be0e6ad8a4a0e62040311416c04299,0x83e2e6a58a5a0e61040520c14c042b8,0x7c60e6ad2a620e4188c101416a042c9]),
(0x48f0a01f08003fc7c087bffff000000000,[0x9c4e198082c480,0x39073148310401,0x3a1d130c4509000,0x144331e21221c0,0x414e3310510bc00,0x3984b1bdc82c480,0x40467100d12c080],[315,12867,1984,1076,1336,38,26,22,18,956,10,6,2,1536,448,8879,2048,1828,13,29,1728,45,707],[0x7c60e6ad2a620a4198e208014c04217,0x7c22e6a56a620e2080a419814c04271]),
(0x860fc1e0087843c7fcffbe1f0000000000,[0x3a05019221300a0,0x29d232184e0b400,0x18224104ea324a0,0x414e3310510c000,0x10c280448a3bcc0,0x21830121a3380a0,0x398a32440e13420,0x80451a0f133c80,0x291a87020b330e0,0x528511eb1b040,0x310ab38203709a0,0x880f20d6549940],[707,54,46,38,26,22,18,948,8891,10,6,2,420,1280,1828,1808,57,1332,41,16959,29,2080,65,1084,1088,13,61,703],[0x8c1ec5b9aa4a0a419cc208016e00817,0x8be0a4b9ac5a0c2080a419c16e00871,0x8c1ea4b9ac5a0a419cc208017000a17,0x8be0c5b9aa4a0c2080a419c17002871,0x83e2a4b5cc59c620810629012808907,0x7c22c5b9aa4a062080e629013e09907,0x845ec5b5ca49d062906208012810970,0x7c60a4b9ac5a0e62906208013e11970]),
(0x8e70601e0ff87c07c0c7b1f8f000000000,[0x104f101a0419500,0x8066124ec2b480,0x10cd0284e444400,0x41c0610cb124020,0x1850d3c44601600,0x31501390111bc40,0x806e11da661200,0x39a04414620c400,0x188060c4ec2b480],[579,50,8887,42,38,804,22,18,1424,30,10,6,2,432,1948,1664,53,1700,13,1088,45,1468,65,703],[0x845ee6b16a498e20810520c12a14087])]

set_option maxRecDepth 9999 in
private def da_17_3 : Ds := [
(0x8e0f61e00ff843c43cf83e1f0000000000,[0x10c26044ab3bd00,0x19027100a932900,0x290501a221300e0,0x10c0b0c5e649d40,0x8229189e851d60,0x3983114064430a0,0x414e3310510c000,0x1a007088cf2c480,0x4ac837284d0b000],[707,50,42,38,26,22,18,944,8879,10,6,2,420,1700,1408,13,16959,45,1456,1680,53,29,1084,65,61,1728,703],[0x8c1ee6b16a4a0a419cc208017204017,0x8c1ee6b16a4a062080e62901740c107,0x845ee6b16a49d062906208012c14170]),
(0x9e70c01e0f807c063cc7b1f8f000000000,[0x188cd2c08809c00,0x1049028d063c400,0x80651250e33480,0x894c923d4861d60,0x1062480ced03900],[579,54,8891,46,42,38,804,1560,30,18,22,10,6,2,436,25,13,33,49,1088,703,1596,1552,1796],[]),
(0x9e0fc1e0087843c7c0f83e1f0000000000,[0x525835904e0b400,0x1bc0a0c52860960,0x414e3310510c000,0x52e236242e03440,0x101ac08d4449560],[707,54,46,42,38,420,1548,26,22,18,948,10,6,2,13,29,16959,1588,1808,49,1536,2080,1084,1856],[]),
(0x41071e7007c07fc7fc6398ec7000000000,[0x28ce2218110c100,0x410c728c4a0a400,0x20e292a20758940,0x414821c4eb0a800,0x190ac4414759920,0x1c1112156651d20,0x395e3310510c000,0x104ee321e488c00,0x1c1092b08759940],[8771,50,42,38,8879,26,960,18,14,676,6,2,1792,703,2060,21,1420,312,2072,45,1824,65,1828,33,29,1852],[0x7460d5258b798e81040520c10a10278]),
(0x40f01ee008787fc7fc4791e8f000000000,[0x312292a1c250d60,0x40467100d12c080,0x29902200690a8e0,0x312292a1c750d60,0x8caf31e2801040,0x316204106b128e0,0x4c5455b90d230c0,0x188b02450709800,0x316274102b12460],[8771,50,42,38,1472,952,22,18,1808,804,10,6,2,25,1920,1424,2048,45,2084,703,448,65,2080,1852,61,33,1828],[0x8c1ee6b16a4a0e520c4101817601071,0x8c1ee6b16a4a0e620c4101417801131,0x8c1ee6b16a4a0e62906208017a011b0,0x7c60c6b96a49d06290620801121900f,0x7c60e6b16a49d06290620801741b00f]),
(0xf00f1ce00f807c07c0c7b1f8f000000000,[0x188cc2bc8809c00,0x10ccf284e444400,0x46e125e469980,0x1882c03e2869dc0,0x3208029c7014420],[575,54,50,8891,42,38,804,22,18,1424,432,10,6,2,25,13,1792,707,1472,57,1084],[]),
(0x60f04ee0087803c7fcff91e8f000000000,[0x188b033d0704420,0x2914349e2e434c0,0x314e82244e0b400,0x2a2273102912860,0x188080c4b033ce0,0x40467100d12c080,0x2922d321c250d20,0x3150e245a750d20,0x215275390c32da0,0x418a32440a12420,0x398832c50e0b440,0x8a9a8724ac22cc0,0x298917212768140,0x2b90b3114768120,0x188b02450709800,0x2b547481c822cc0],[12867,22,18,824,1808,10,6,2,46,38,8875,804,25,1296,703,1820,2084,1088,1312,41,12855,948,53,57,444,29,65,1976,33,61,1588],[0x8c1ee6b16a4a0e520c4101817c00871,0x8c1ee6b16a4a0e520c4101817e00a71,0x8c1ee6b16a4a0e520c4101818002871,0x8c1ee6b16a4a0e629062080182029b0,0x8c1ee6a92c5a0e520c4101818404271]),
(0x31071e700ff83e03e06398ec7000000000,[0x2c1111912659d40,0x20450a4cd23060,0x215101996151d20,0x2222628c4b0a800,0x5a510538ad1b080,0x118253807143c80,0x2194748a0c1a0a0],[12867,26,18,14,6,2,308,1664,50,42,38,676,703,1420,33,45,304,21,1472,956,9,29],[0x8c1ee62d496a0e62906208018610278]),
(0x30f01ee00ff843c43c4791e8f000000000,[0x2994059d2d43080,0x331112354549d60,0x2988a621a049d60,0x100af31e240a060,0x40467100d12c080,0x2310e2b54759920],[12867,22,18,820,1680,10,6,2,50,42,38,804,703,1424,25,816,45,2084,53,448,1440,1968,33],[]),
(0x38f04ee00ff803c43c8791e8f000000000,[0x2914049ccc6ad00,0x6a4ee2a96662080,0x218ab89d4368980,0x291686193151da0,0x315692218069d40,0x40467100d12c080,0x22d116b12629d40,0x38468100d12bc80],[12855,22,18,10,6,2,46,38,812,695,804,25,1552,1296,1964,49,1564,2084,41,1312,1088,1852,33,707],[]),
(0x71071e7007c03e03e06398ec7000000000,[0x191904154058520,0x215101996151d20,0x4242b029c468d80,0x2a2111914749960,0x2222628c4b0a800,0x3d11105a661dc0,0x310a238c3044400],[707,54,50,42,38,26,18,14,676,8879,6,2,304,33,1792,9,21,16959,1420,57,45,29,1852,1440],[]),
(0xf00f1de00f807c07c087a1f0f000000000,[0xc46090ec2b500,0x290e2300291a900,0x31d405a1312c080,0x18507100b133c80,0x21cab3460048540,0x414e3310510c000,0x10c9133cec08100],[707,54,50,42,38,1456,1804,432,26,22,18,932,29,10,6,2,13,1792,57,1828,45,1424,1088,1084,703,2080],[]),
(0x20f03ee00ff843c23c4791e8f000000000,[0x188b033d0704420,0x5a98d424d12c080,0x3110328029128e0,0x2b50a3452761160,0x628906a1c549960,0x8ce60450223ca0,0x40467100d12c080,0x218a98a1a350980],[8771,46,42,38,1600,948,22,18,1680,804,25,10,6,2,703,1552,2084,448,49,1568,33,2056],[]),
(0x30f03ee00ff843c03c4791e8f000000000,[0x3116051d2d430a0,0x315675350964480,0x611674b50a338a0,0x290c94362c51d60,0x11c26180912bd00,0x40467100d12c080],[12867,22,18,820,1680,10,6,2,42,38,8879,804,25,1424,45,703,2084,2080,1692,1088,956,33,29,1856],[]),
(0x4907a10f030067c5e07c3ffff000000000,[0x21cc22b90304020,0x204c8138a704460,0x883099d139500,0x120113906571820,0x3143013cf11a080,0x390c828c510c000,0x11cac33a2801020,0x410c728c510bc00,0x290ef0450130860,0x298612441013ce0,0x314871c40f44040,0x190ae324503bd00,0x700480a48c3ac60],[443,12867,38,22,820,1684,16699,14,6,2,304,2076,9,1536,568,49,707,65,2060,45,1932,1468,33,1336],[0x8c1ee6b16a4a0e4198a20801880420f,0x8c1ee6b16a4a0e3118a408018a0428b,0x8be0e6ad8a49d03118a408018a0430b,0x8c1ee6b16a4a0e520c4608018c04383]),
(0x4833a01f06004fc7c0e63ffff000000000,[0x10c060c08c438e0,0xce80b8c514480,0x31c441bc10444a0,0x299c121c6813c00,0x104a71910e044c0,0x404e53381120c40,0x290ee32c510bc00,0x2a00f092233b8c0,0x39073148310401,0x7118512c6a0a400,0x41cb008a2031060,0x1428199c714480,0x15867106b12420,0x30cb024441400e0,0xd66708ac22420],[443,12867,38,26,948,1688,16699,18,10,2,700,1536,5,2056,1336,49,707,1080,1936,1548,33,1088],[0x7c60e6ad2a6186229d0408018a04217,0x8c1ee6b16a4a0e62906208018e0423c,0x8c1ee6b16a4a020398a418819004315,0x8c1ee6b16a4a0a4398620801920431c,0x8be0e6ad8a4a0a4188e608019204334]),
(0x4938a20f06004fc3e063bffff000000000,[0x104ac2410771800,0x284d1438e020c40,0x208a819dc60c400,0x104ee3307144000,0x39073148310401,0x94474007133880,0x290ce3ac5143c60],[443,12867,38,26,948,1688,16699,18,14,6,2,2048,45,1336,700,21,1932,61,707,53,1540,956],[0x7c60e6ad2a618a440c470801920421b]),
(0x4887a08f01c071c6e0bc3ffff000000000,[0x104a723871400c0,0x4142f140e624460,0x100ae204c33c500,0x38445020ce1c480,0x290674442f140c0,0x104043c4cb438a0,0x410c728c510c000,0x304ae3a22400c40,0x410e628c510bc00,0x194f0044c240480,0x71d865a04a0a400,0x1943013cd141c80,0x1902f140e62c500,0x9237050c3acc0],[571,12867,38,18,14,692,1676,6,2,300,1408,304,1536,1952,1964,1336,16827,9,49,704,57,1824,45,1080,703,1436,952,2080,29],[0x8c1ee6b16a4a0e61040520c194042c3,0x8c1ee6b16a4a0e62906208019604307,0x8c1ee6b16a4a0e61040520c19804343,0x8be0e6ad8a4a0c71040520c19804383]),
(0x4998a0f100387e061c33bffff000000000,[0x41c2e12ccf24460,0x410310384531c60,0x2984e0b1111c080,0x31503390510b800,0x4048f1c40639440,0x411e538c4e0ac00,0x71d882acc922860,0x39073148310401,0x1e250a0cf18880,0x806f2410689440,0x418b11904e09c00,0x1a18071ccb2a480,0x199607150c3a480],[571,12867,38,30,1068,1436,22,14,6,2,308,1664,816,2068,1548,1948,1336,1468,1600,703,1556,17,57,1464,9,33],[0x7c60e6ad2a620c729062080198042b8,0x8c1ee6b16a4a0e62906208019a043e0]),
(0x48878c8f01c071c7fcbc371b8000000000,[0x80a72386234500,0x308a92386809c00,0x89d1019674a140,0x2903013cd141c60,0x410c728c510c000,0x88cb40dc539000,0x291071c43013cc0,0x88033450a224a0,0x814849dd132c40,0x700cb0898752120,0x3a0d10086e204a0,0x7002b3304849d40],[571,12867,38,18,14,692,1676,6,2,292,300,1408,1280,9,703,41,16827,2084,2080,1304,704,1436,25],[0x8c1ee6b16a4a0e62906208019c05107]),
(0x80f22870c601cc2f0f83ffff000000000,[0x214d143c2714060,0x2142704071438c0,0x38e0243ccd2c480,0x290c343c10144e0,0x80441b8eb2c4c0,0x290e61b8510bc00,0x321c70c0112b080,0x214661402f444e0,0x10c2d03d04894e0,0x299e12444e3c060,0x3a1e6140692b480,0x45073148310401,0x29220798f01b840,0x2922733c301b840,0x292263b8700bc00,0x29dc38902f040c0,0x299ee3860288c80,0x299e8244f01b840,0x29dc8244d00bc00,0x291013b871040c0],[8771,8767,38,18,10,2,704,1416,444,1536,184,1808,5,1672,699,1936,1568,1792,57,1692,2064,696,21,65,1088,1408,1560,1976,61,956,832,41,5291],[0x8c1ee6b16a4a0e6080a41881a0002c5,0x8c1ee6b16a4a0e6290201881a2002d1,0x8c1cf6356a4a0c7290620801a2002d4,0x745f05b12a69c86188202a01a400331,0x7460f62d2a69cc4188a80801a400334,0x6c60f7316a4a0e6290620801421c030,0x73e114ad8a690c53a0620801661c210,0x73e114ad8a69907290620801921c230,0x8c1ee6b16a4a0e6290620801ac1c610,0x8c1ee6b16a4a0e6290620801ae1c630]),
(0x88723310f0007c19cbc3ffff000000000,[0x8803298f143c80,0xc88088ce2c4e0,0x190251401133900,0x310602a0503c420,0x28607308911bd00,0x219c7194510c000,0x314e243c8d0c400,0x20c100c4ae30900,0x3162043c9013420,0x96023cc3741a1,0x88b43ce609620,0x100871c4a133900,0x10ce38e2809440,0x20e277203003040,0x45073148310401,0x316237a0500b400,0x298300446f40880,0x221c71c41013020,0x321e72c41013420],[8771,8767,38,22,14,6,2,316,1548,576,1408,312,1940,9,1792,1684,699,1920,45,1696,1804,832,61,2060,65,25,1332,1436,17,41,707,33],[0x8c1ee6b16a4a0e62906208019e0022b,0x8c1ee6b16a4a0e3118a40801a40030b,0x8c1cf6356a4a0e628c440801a400323,0x8c1ee6b16a4a0e6290610081a600329])]

set_option maxRecDepth 9999 in
private def da_17_4 : Ds := [
(0x8632227096034c3b0ce3ffff000000000,[0x10cb13402f41c80,0x385e8300511b8a0,0x1a1e42c0cd3c440,0x10d1123c27340a0,0x390080c0ce14460,0x391e8340b11b840,0x3106e144e809400,0x298030bd0b144e0,0x410020c0cc1c4e0,0x21c411b910044c0,0x38dc5308910bc00,0x391e8340ae1a440,0x204e2345002b860,0x46e11e25220c0,0x188c42c02f3c500,0x1a28390612b840,0x408e0244a30c0c0,0x121e1190d12c0e0,0x188c82c48f09c00,0x45073148310401,0x19cd12c02f20900,0x18a282c02f3b480,0x1160643c8d3a460,0x18a217a0ad340e0,0x1a1e1144b0334e0],[8771,8767,38,10,2,448,1408,176,184,699,1672,1568,5,1820,1536,1928,1816,57,1428,2064,61,1976,1792,1076,65,1940,1552,2056,560,1432,2080,960,13,2104,812,1944,700,8763,41,5291],[0x845ee6b12a5a0a438c203081a20021d,0x83e2e6a58a59ca3410203081a20024d,0x8c1ee6b16a4a0e6290620801a80025c,0x8c1ee6b16a4a0e6290201881aa00271,0x7c1d14b56a61ca3120860801a200274,0x839f14b1aa58c462902041c19e0028d,0x8c1ee6b16a4a0e6290620801b0002a5,0x73e305a58a688c4394201a01a6002b1,0x7422f6256a68cc23948808019e002b4,0x8be0e6ad8a494e4418201881aa00351,0x7ba114adaa608a838c860801a200354,0x7ba305a5aa61488398201881b200370,0x8be0e6ad8a494e4418620801b000385,0x8c1ee6b16a4a0e6290201881b8003a1,0x7c22e6a56a620c4394620801a4003b0,0x745f05b12a69cc5110201a01a6003c1,0x7460f62d2a69cc51888808019e003c4,0x7c60e6ad2a61cc5410620801a4003e0,0x6c60f7316a4a0e6290620801461c080,0x745f05b12a699072906208016c1c280,0x8c1ee6b16a4a0e6290620801ba1c680]),
(0x8a323c10c601cc07cae3ffff000000000,[0x4a333d1113880,0x10c24040f133d00,0x419a4896071b040,0x219e51b8510c000,0x314e04386c0c480,0x10d1133cb009000,0x4e22bcd11ac80,0x10d013bcad04480,0x95e80444b1b880,0x219e80c0111b840,0x82242bceb1b840,0x18a257a0900b400,0x219e5138700a400,0x1a1e5118910c000,0x82277946b23840,0x1a1e6144900b400,0x45073148310401,0x95e70444e22c60,0x95e60448b13860,0x82242bd0b1b840,0x1a1e71441023420],[8771,8767,38,10,2,448,1408,188,184,699,1672,1568,1816,1920,5,1812,1564,57,1696,1792,1076,1428,2072,1692,65,2056,940,816,1928,17,1560,696,1556,572,2064,13,5291],[0x7c22e6a56a608a7010683041b000235,0x839f14b1aa59506390201881a40023c,0x741f14b16a69848194870801a200247,0x745f05b12a68c483142021c1a20024d,0x8c1ee6b16a4a0e6290620801b20026c,0x8c1ee6b16a4a0e6290620801b400295,0x8c1ee6b16a4a0e6290620801b6002c3,0x839f14b1aa598e5410201881b6002cc,0x845ee6b12a59d06290620801a400313,0x7ba305a5aa600a7110c11a01b000315,0x83e2e6a58a595071182020c1b800331,0x83a2f625aa58907298830801b800334,0x745f05b12a69ca8310201881b200343,0x6c22f72d8a4950621c6208014a1c010,0x741f14b16a698872a06208016a1c210,0x8c1ee6b16a4a0e6290620801bc1c610]),
(0x8f022870c601cc2f087bffff000000000,[0x188a8240d10bc00,0x14c3204513b900,0x1a005104f0244c0,0x290e61b8510bc00,0x188050bcd1240e0,0x395a08904b43c60,0xa1c200c912c0c0,0x214c30bd0e3c440,0x1882543c10244e0,0x299e12444e3ac60,0x96060105143860,0x4a3340ee44440,0x96023cc3741a1,0x292217984b1b8e0,0x45073148310401,0x8228340ae13060,0x19e051450f0b400,0x18a283c0cf0b400,0x8228340ee1b040,0xa1c3044cc2c080,0x9a050444e43060,0x299e8244ee1ac40,0x18a2743cd02b480,0x29dc8244cf0ac00,0x1a1e11448d2c0e0,0xa1c7044d02b080,0x8222340ee43060,0xa1c7044902b0c0,0x18a2443cd03b4a0],[8771,8767,38,18,10,2,448,1424,700,1536,184,1672,699,1808,1928,1568,5,2056,1436,1936,57,1560,1984,61,1792,21,816,1976,1076,2048,1088,1816,1340,707,41,65,33,29,25],[]),
(0x8332079078043c70ce63ffff000000000,[0x188070c08e34500,0x4a723c7142cc0,0x419c419c510c000,0x188a8238d10b000,0x398882c02d1c440,0x31c030c08f14500,0x406001bc513b8c0,0x10ce03389144020,0x40201338e91bc40,0x406003b8cf14460,0x40de23b8d10c000,0x45073148310401,0x419c713c700a400,0x409e30402e3a4c0],[8771,8767,38,26,18,10,2,960,1424,688,1544,440,1688,21,1792,699,57,1680,1944,2056,61,1920,172,1408,5,1552,1080,41,5291],[0x6c60f7316a4a0e6290620801501c100,0x7460f62d2a6a062080a43981681c300,0x8c1ee6b16a4a0e6290620801be1c700]),
(0x958227108383e031c53bffff000000000,[0x804431c6f444a0,0x20e21720ab330e0,0x888f1c0d139400,0x411a588c4c0ac00,0x31c24138111bca0,0x11c26014911c100,0x20e274384c32ca0,0x38de5310510b800,0x311e588c4e0ac00,0x20e264384b2b0e0,0x39a037944e0a400,0x104e80447033ca0,0x104901bcb139800,0x38828044b023c60,0x3846f21a2512000,0x39a0478c4e0a400,0x395e3810510b800,0x20e254384b3b0c0,0x395e480c4e0a400,0x104063c51023ca0,0x388280449033ca0,0x29c440b81034460],[8771,8767,38,14,6,2,320,1420,560,568,699,1664,1548,1820,17,57,2048,1440,1816,45,1556,1920,49,2076,61,956,2104,9,1944,65,1852,1600,696,1948,1068,828,1964,8763,29,707,5291,25,21],[0x7c60e6ad2a614e4198410201aa00269,0x7c60e6ad2a61c86284031201b600361,0x8c1ee6b16a4a0e6290620801c000368,0x8c1ee6b16a4a0e628c440801c200383,0x8c1ee6b16a4a0e6290620801c400398]),
(0x8ac20f10f0007c61ca9bffff000000000,[0x80441c0ee34500,0x49133cb03a040,0xa1c723c7114000,0x219c81c0510b000,0x41e0233c8d04420,0x91e6140ee04500,0x19dc6114910ac00,0xa1c61407123c00,0x30222404a43c060,0x808733c7144040,0x21c723c7012420,0x11c060c4882bc60,0x46723cce44440,0x5033b8b113c80,0x8104338b114060,0x45073148310401,0x385051448f30060,0x21c61406f22420,0x4e41407143cc0,0xa0723cce0a500,0x10de43b91102c20],[8771,8767,38,2,192,1436,956,1560,820,699,1696,1792,1684,2072,1928,5,2064,1804,1920,1084,57,1428,184,61,1548,1800,1692,2048,428,1416,65,1552,688,1688,1420,21,576,312,5291],[0x845ee6b12a598a7410620801a600247,0x73e305a58a6986511d040801b80024b,0x7460f62d2a69103118a70801b80028b,0x83e2e6a58a598e5408640801a600293,0x73e114ad8a69d05118640801b8002c3,0x8c1ee6b16a4a0e6290620801c6002d4,0x83dd14b58a58865418e40801a60030b,0x7c60e6ad2a620e520c460801a00031c,0x8c1ee6b16a4a0e6290620801ce00334,0x8c1cf6356a490662a0e20801c60034c,0x73e305a58a6946411cc80801a000354,0x745f05b12a69483120c70801a000394,0x839f14b1aa588e430ca80801c600398,0x6c60f7316a4a0e6290620801561c003,0x73e114ad8a69844014233a01641c201,0x73e114ad8a6a08611c650801901c203,0x8c1ee6b16a4a0e6290620801da1c601,0x8c1ee6b16a4a0e6290620801dc1c603]),
(0x8b820f10f0007c61ca3bffff000000000,[0x88881bcae044e0,0x444320f01c4a0,0x199c7214510b000,0x291a188ceb33100,0xa1d101e0410de0,0x20e267144c0ac00,0x408901bcd109c00,0x888f2c0f101900,0x104e7c163015a1,0x419e3814510b400,0x104064448f2c0e0,0x41e03798510b400,0x89050446f3c080,0x10223438af24020,0x121c50c41023c60,0x10223438d00bc80,0x4088f1c0f109800,0x408050c46f240e0,0x10406444b023ce0],[8771,8767,38,14,6,2,320,1420,560,568,699,2048,1696,1560,1804,1692,1556,1920,9,1792,1688,692,2080,1088,2072,1952,1724,1684,1332,2096,33,65],[0x8c1ee6b16a4a0e6290620801c8002d8,0x7460f62d2a6a083118a70801aa0030b,0x7460f62d2a6a0c5384041881b600323,0x8c1ee6b16a4a0e6290620801ca00338,0x8c1ee6b16a4a0e6290620801cc00358,0x8be0e6ad8a4a0c7290620801cc00398]),
(0x8b820f10cc019c61ca3bffff000000000,[0x99f10160811dc0,0x104901bcd141c00,0x121c733cb10c000,0xa1d101e05119e0,0x30dc7290510b000,0x1048e1c0b132000,0x40de5390510b400,0x291c688c4c0ac00,0x19e5438e90c040,0x1048f1c0f141800,0x89040446f3c0c0,0x45073148310401,0x3160470c4c0a400,0x41e037900d14420,0x41e0478c4d0a400,0x308040c5103b860,0x308050c50e240e0,0x40226104b023c60,0x82264388f2c040],[8771,8767,38,14,6,2,320,1420,560,564,699,1676,1792,1560,17,1696,1920,1556,1436,824,2072,1692,2100,57,2048,9,1816,684,65,1084,1952,1836,1340,2096,1548],[0x8c1ee6b16a4a0e6290620801d0002d8,0x8c1cf6356a498a8390620801d000338,0x8c1ee6b16a4a0e6290620801d200358,0x73e114ad8a6a0c7290620801cc003e0,0x6c60f7316a4a0e6290620801581c007,0x73e114ad8a694c7204031201481c201,0x73e114ad8a694e82040618818a1c203,0x73e114ad8a6a0c7290620801981c207,0x8c1ee6b16a4a0e628c410101d41c601,0x8c1ee6b16a4a0e628c440801d61c603,0x8c1ee6b16a4a0e6290620801d81c607]),
(0x99820f10f0007c61c33bffff000000000,[0x89113c08f300a0,0x391e540c510ac00,0x88e04408f2c4c0,0x10e07090d12b800,0x2920730c510b000,0x8868244ee280c0,0x3220329c510b400,0x95e411911040e0,0x45073148310401,0x1008f31e2309500,0x96023cc3741a1],[8771,8767,38,30,22,14,6,2,320,1436,1084,1556,820,1792,17,1692,57,2068,699,1804,1420,1948,1548,2048,556,9,1976,5291,707],[0x845ee6b12a58c48398a40801b20022b,0x83e2e6a58a5a0e3118a40801b20028b,0x83a2f625aa5a0e628c440801b2002a3,0x741f14b16a688e430ca10201c6002a9,0x7c60e6ad2a620c7290620801cc002b8,0x7ba114adaa620c419ca20801cc002e8,0x7c1d14b56a6106831ca20801cc003a8,0x6c60f7316a4a0e62906208015a1c007,0x7460f62d2a68c41014873201621c201,0x7460f62d2a68c410148839818e1c203,0x7460f62d2a698a41a0e208019a1c207,0x8c1ee6b16a49cc520c410201de1c601,0x8c1ee6b16a49cc520c480801e01c603,0x8c1ee6b16a4a0e6290620801e21c607]),
(0xc640220f09c031c3e0ffb7fbf000000000,[0x21a0828c4f09c00,0x100a8204f119a00,0x40860090b0344e0,0x3888e1c0c809400,0x29da221a1143c60,0x88f03309143800,0x41073148310401,0x28c0f0c4e8208c0,0x3100f444e1188a0,0x8118540c4d0ac00,0x82025034ec1ac80,0x88053c60e41880,0x1041032065244e0],[323,12863,808,1472,804,18,14,692,6,2,1304,9,1792,38,703,960,1932,1948,1820,33],[0x845ee6b16a4a0a438c460801ac1081b,0x8c1ee6b16a4a0e6290620801e410887,0x845ee6b16a4a0c7188a40801ba1088b,0x845cf6356a4a0c7204031141ba10899,0x8c1cf6356a4a0e61040520c1e4108b8,0x7c60e6ad8a49cc4189010141bc10989]),
(0xc6c0220f09c031c3e0ffa7f3f000000000,[0x19e082184f09400,0x21e06104051c500,0x8906014f01c480,0x290d03b45143c60,0x41073148310401,0x19511088f030080,0x88f03309143800],[451,12863,38,932,26,1304,18,14,692,6,2,9,1792,1932,703,1680,1592],[0x845ee6b16a4a0a438c460801ae1081b]),
(0xce40220f09c031c3e0dfb7fbf000000000,[0x21a0828c4f09c00,0x10ca70901034500,0x200282887139a00,0x3888e1c0c809400,0x41073148310401,0x3982503c4e24460,0x28cf03343143c80],[323,12863,812,1432,808,42,804,38,33,18,14,692,9,6,2,960,703,1792,1944,1820,21],[]),
(0xcec0220f09c031c3e09fa7f3f000000000,[0x19e082184f09400,0x11e062846404500,0x8906014f01c480,0x41e031182524400,0x1006c2390609e00,0x41073148310401,0x308e3080b123900,0x28cf03343143c80],[451,12863,42,38,932,1436,18,14,692,6,2,26,9,1792,703,33,1944,21],[]),
(0xc7002079078043c70cff9feff000000000,[0x398a823c500b400,0x39070094d112000,0x10ce13149144000,0xa0e0338b11bc40,0x1048e3410501c60,0xa0461bcae3c400,0x2146613431830e0,0x398a823c510b400,0x31e0823c4d0ac00,0x40cee3444509000,0x806714608238a0,0x40cce2444709400,0x18a08238ac0ac00,0x31c020c4882bc60],[323,12863,1064,1472,1060,26,18,10,2,440,1312,21,1680,38,703,192,1920,1944,1796,1800,29],[0x845ee6b16a4906241cc50801bc10817,0x845ee6b16a4a0e6290620801be10833,0x7460f62daa49c88080c51881ba10847,0x7c60e6ad8a490e8188202981ac1084d,0x7460f62daa490c829c201881bc10853,0x845ee6b16a48107314830881da10855,0x845ee6b16a49107188c50801d410874,0x7c5d05b58a49020188e82981ac108c5,0x845ee6b16a4a0e6290620801de108cc]),
(0x878217109c031c51cc3bffff000000000,[0x104ae23ce8044c0,0x121c48182f044e0,0x888f2c0c704500,0x88902b906044e0,0x11de38180e44420,0x11de372031040c0,0x8905044f023c60,0x388ae240d10a000,0xa1c77c0ca12400,0x120702bce604420,0x45073148310401,0x388702b90604420],[8771,8767,38,18,14,688,1548,6,2,320,312,1420,1792,21,1696,57,1676,699,1564,61,1920,1840,1836,45,1600,65,952,9,1084,2052,2100,812,8763,5291,707],[0x73e114ad8a69cc520d020801c40020f,0x7c22e6a56a620c5390620801d0002d8,0x7c1d14b56a61905390620801d000358,0x7ba114adaa618a8390620801d000398,0x73e114ad8a6a0e620ca20801ca003c8,0x6c60f7316a4a0e62906208015c1c007,0x745f05b12a69cc5104041a01441c201,0x745f05b12a6a0e51040620c1881c203,0x73e114ad8a6a0e61040520c1961c207,0x8c1ee6b16a4a0e6104041941e61c601,0x8c1ee6b16a4a0e61040520c1e81c603,0x8c1ee6b16a4a0e6290620801ea1c607]),
(0xc6032079078043c70cffbf9fc000000000,[0x398a823c500b400,0x286001910734440,0x4c33b89113d00,0x20d06114303c400,0x188a0238ec44020,0x386004186514480,0x80f1338af1a040,0x18830030d12b880,0x41073148310401,0x40cee3444509000,0x8198821cad1ac40,0x20da0808ec32ca0,0x40067144c1238a0,0x40cce2444709400,0x21ca21820134500],[451,12863,38,164,2,1280,26,948,18,10,1680,21,1084,1944,1552,1088,703,29,1800,1824],[0x845ee6b16a49107188c50801d610874,0x845ee6b16a4a0e6290620801e0108cc,0x7460f62daa49cc8080622901ae1094c,0x7c60e6ad8a49106394430801dc10954,0x745f05b1aa49c62080c82901ae109c4]),
(0xc60720f10f0007c61cffbf1f8000000000,[0x41cc12bc6d14000,0x20a00304682c4e0,0x10c87004d1438a0,0x314881b4303b000,0x419e3394510b400,0x9dc61207123c00,0x311a080d113b0a0,0x40cb130a01200e0,0x2922730c500b000,0x890e3c46621400,0x2a18081ccd22c60,0x291a080d0c3acc0,0x1048f31e2301500,0x122708ca2438c0],[579,12863,38,30,22,14,6,2,292,568,1280,1084,1948,9,1804,1684,1076,57,1692,1548,1840,25,703,33],[0x845ee6b16a4a0e4198a20801d8108e8,0x845ee6b16a4a0e6290620801e210998])]

set_option maxRecDepth 9999 in
private def da_17_5 : Ds := [
(0xcf002079078043c70c7f9feff000000000,[0x398a823c500b400,0x184d1114e880080,0x1982511c0824600,0x1048e3410501c60,0x41073148310401,0x400471bc8e34420,0x1dd0418510bc60],[323,12863,1068,1440,1064,42,1060,38,21,18,692,13,10,192,2,26,703,29],[]),
(0xce032079078043c70cfe3f9fc000000000,[0x398a823c500b400,0x286001910734440,0x118b120d0138200,0x398300350f244a0,0x189100b0ee244a0,0x41073148310401,0x19c91408d009400],[451,12863,42,38,164,1412,26,948,18,10,21,2,5,688,13,703,1944,1800,1088,1824,1592,1408,1688],[]),
(0xce0720f10f0007c61cfc3f1f8000000000,[0x40600388862c460,0x219c7194510b000,0x315043b0301b400,0x90609c7123ca0,0x886723cd103900,0x3110538c510c000,0x1990c3c60128880],[579,12863,42,38,292,1416,30,22,14,2,6,1084,1408,9,568,1804,1948,1556,816,17,1548,1692,699,1972,25,316,1728],[]),
(0x9b021e10b8023c43c27bffff000000000,[0x188b023cd10a000,0x3882800cd12b880,0x188af3c10604420,0x4082700cd12bc80,0x316088904d0b060,0x395c08906c12c20,0x102251850e340e0,0x8ce444e519020,0x45073148310401,0x96023cc3741a1,0x10c26044f0238a0,0x188050c48f34100,0x3082800cf12c080,0x18228104ee2c080,0x415e08906d12c20,0x10c050c4cf3b900],[8771,8767,38,18,10,6,2,448,1424,688,440,1792,1564,1680,699,1920,53,1696,21,1560,45,2048,1440,13,2100,832,57,1084,49,2096,65,952,61,707,5291],[0x745f05b12a698a41a0e20801c000217,0x73e114ad8a698a720c410201d000271,0x7460f62d2a698e520c410201d0002b1,0x745f05b12a69cc520c410201d000331,0x745f05b12a69cc520c410201c8003c1,0x8c1ee6b16a4a0e6290620801ec003d0,0x6c60f7316a4a0e62906208015e1c00f,0x745f05b12a69cc520c4102014e1c201,0x745f05b12a6a0e60806229018c1c203,0x745f05b12a69cc520d020801941c207,0x8c1ee6b16a4a0e6290620801f01c20f,0x745f05b58a49cc520c410201ee1c601,0x8c1ee6b16a4a0e6290620801f21c603,0x8c1ee6b16a4a0e620ca20801f41c607,0x8c1ee6b16a4a0e6290620801f61c60f]),
(0x4887c08e38006e07fcbc1feff000000000,[0x221c728c5009800,0x2142f140e644460,0x9486008713b900,0x2a0500bcc724460,0x221c628c4f09c00,0x410e628c510bc00,0x105c8044eb234a0,0x105c8044ed32ca0,0x82231390d32ce0,0x2a0672440f34040,0x410c728c510c000,0x190ae4300f340e0],[315,12867,1064,1592,1060,18,14,700,6,2,707,2072,9,1664,1312,38,53,2060,696,1468,45,2100,1932,29],[0x839f162daa4950720cc20801e60500f,0x73e115b58a490c7081051881d40504b,0x745f06356a498e8290620801e405078,0x741f16356a490e6081051881d40508b,0x73e305b58a49907290620801e4050b8,0x8c1ee6b16a4a0e61040520c1ee050c3]),
(0x48f0c01e38007c07fc879feff000000000,[0x8cc411c0e444a0,0x39073148310401,0x1181129d041b820,0x414e3310510bc00,0x3a1d130c4509000,0x188ed341d10a000,0x40467100d12c080],[315,12867,1984,1064,1592,1060,1312,26,22,18,956,10,6,2,1664,29,1936,1344,707,45],[0x7ba305b1aa498a41a0e20801e405017,0x7c5d06b16a498e2080a41a01e405071]),
(0x4907c10e33005e07fc7c33f9f000000000,[0x21cc22b90304020,0x384857180244460,0x491188c7438a0,0x220650880e3c4c0,0x11cae1902604500,0x8883019d139500,0x2984f0c10724460,0x29a277c10a22460,0x298881c4f013c20,0x314672443013d00,0x20cae3300f3c100,0x700480b08d3ac60,0x2902f1222019cc0,0x29a088bcea1a480],[443,12867,38,804,22,1300,14,572,6,2,1964,1692,9,1664,568,707,1952,2060,53,45,1932,33],[0x839f162daa4a0e4194c20801e80500f,0x73e115b58a498e1011051881d60508b,0x741f16356a49cc1011051881d60510b,0x839f162daa4a0e100c462901f205183]),
(0x887a08f05c051c6e0bc3ffff000000000,[0x2143013cc71c500,0x310602a0503c420,0x1a1872145009800,0x104c8044ec2b880,0x32183714510c000,0x410e628c510bc00,0x291071c41033c40,0x9a27100ae23060,0x10223098ae430e0,0x3088e1c50709400,0x50b31dc389040,0x2142f140e644460,0x3218470c500a400,0x30a074048e2c460,0x45073148310401,0x11823044ec238a0,0x394861c40f13420,0x2922640c500bc00,0x221a678a072c460],[8771,12863,18,14,704,6,2,1408,304,38,692,1536,1676,699,2060,65,1436,9,1824,2096,1560,832,21,1964,61,2080,2104,57,1464,53,12859,41,25,707,33],[0x8c1ee6b16a4a0e61040520c1f8002c3,0x8c1ee6b16a4a0e6290620801fe10278,0x6be0b8b1ca499071040520c13c12078,0x6460f7356a4a0e62906208010818138,0x6c60f7316a4a0e6290620801401c100,0x73e114ad8a6a0c72906208014c1c300,0x83e2e6ad8a49907290620801e41c700]),
(0xc80f21e10b8023c43cf83ffff000000000,[0x188cf2b91109c00,0x414e3310510c000,0x8ef32d0419420,0x10228184ab23cc0,0x10c26044ab3bd00,0x10c080c48f2b8c0,0x10d07080cf2c480,0x10466030ee2ac80,0x38066105112b880,0x104051b4cb43c80,0x398a32441013020,0x320812c4ed14060,0x104ef2450519800,0x2a2273103013460,0x45073148310401,0x81e7591c912860],[12863,22,18,816,1552,10,6,2,38,707,428,1408,820,1680,1820,1708,1696,944,25,49,1724,65,12859,1456,1076,53,61,1344,13,57,703,41,33,29,1728,1592],[0x8c1ee6b16a4a0e4198a20801fa00217,0x8c1ee6b16a4a0e520c410181fc00271,0x8c1ee6b16a4a0e520c4101820000671,0x8c1ee6b16a4a0e4198a208020200a17,0x8c1ee6b16a4a0e520c4101820401271,0x8c1cf6356a49d0520c4101820402271,0x73dab8c18a49cc2080a41a018403071,0x8c1ee6b16a4a0e520cc208020604287,0x8c1cf6356a49d0520cc208020608307,0x845ee6b12a5a0e6290620801f0103b0]),
(0xc607217109c031c51cffbf1f8000000000,[0x28c470c00434500,0x314110c043220e0,0x2141010cc1444e0,0x4060028871218e0,0x410c728c510c000,0x380483048e2c460,0x104c50446e43c80,0x2906d3a18180a20,0x4bc6e4284d0ac00,0x81e78b909128c0,0x41c911945009800,0x195608110d3b0c0,0x1048f2a22730c00,0x11a28080ae23ce0],[579,12863,38,292,6,2,1280,18,14,688,692,1548,1676,21,1820,1944,944,1724,49,1816,53,57,832,9,41,1076,1840,699,2072,1600,65,1340,5295,33],[0x845ee6b16a4a0e6290620801ea10878,0x7460f62daa498e8290620801d8108d8,0x745f05b1aa49cc8290620801d810958,0x845ee6b16a4a0e5310620801f410998]),
(0x687a08f05c051c6e0ffaf178000000000,[0x41824140ee2c460,0x89464a19101dc0,0x2144f0c0f119900,0x381e26848a1a4a0,0x105d101d8849940,0x391261944f0b400,0x2a1a0798911c0e0,0x2922640c500bc00,0x896861dca32400,0x8a2861dca32400,0x21e021c50f2b4c0,0x8803344ee230a0,0x28cf0221a6889e0,0x30a07884ae1b080,0x104c5044ec23900,0x21e2628c4f0b400],[12867,18,14,6,2,296,1280,38,703,304,692,1536,1676,1956,1824,9,1308,932,41,1560,1712,1084,57,2096,1692,12863,25,2104],[0x7c5d05b54961cc81040520c20404307,0x745f05b1aa4a0c71040520c20004907]),
(0xc60f21e10b8023c43cffbe1f0000000000,[0x10ccf2b91109c00,0x18927521d103c20,0x8ef3250419420,0x414e3310510c000,0x894849df103860,0x10c2f0452571940,0x10d8f081c651120,0x31da3290500b100,0x8c05888ca3a500,0x94849dee0ac60,0x89474a1cb03c60,0x548711eb12460],[12863,22,18,816,1552,10,6,2,38,420,707,1280,820,13,1952,1820,1680,41,1700,944,1592,12859,1724,25,65,1332,61,703,1728],[0x8c1ee6b16a4a0e4198a208020800817,0x845ee6b16a4a0e6290620801f6109b0]),
(0xce40217109c031c51cdfb7fbf000000000,[0x4088f1c0c709400,0x390a0140c144460,0x20ca009a023c500,0x3888e1c0c809400,0x404c7100b123c60,0x384c8100b123860],[323,12863,812,1432,808,42,804,38,29,18,14,692,21,6,2,320,703,1676,49,33],[]),
(0xce18210f08383e05e0f3bcfe7000000000,[0x3120728c4f0a000,0x31203088053c500,0x3a011098a410e00,0x192277b9092acc0,0x404d1288871c000,0x20dc88bce932ca0],[451,12863,42,38,548,1424,22,824,6,2,9,14,17,304,1664,1940,1812,1420,832,45,29,308,25,703,1696],[]),
(0xce07217109c031c51cfc3f1f8000000000,[0x30a00404871c4a0,0x308af2391109c00,0x3910c3020128860,0x290f130c500a000,0x10403418f12bc80,0x290cc41e2118a00,0x380483048e2c460],[579,12863,42,38,292,1416,18,14,688,2,6,1548,692,9,1408,21,1952,1820,1676,1816,45,1944,12859,1600,316,703,832,33],[]),
(0xce0f21e10b8023c43cf83e1f0000000000,[0xc2a7897172120,0x188280448f3b8c0,0x18447880a9228c0,0x414e3310510c000,0x1022908dee59d40,0x298e8234500b000,0x29907230500b400],[12863,22,18,816,1552,10,6,2,42,38,420,707,1408,13,820,25,1952,1820,1680,45,944,1700,1572,1084,12859,952,703,8879,1728],[]),
(0x1887a08f05c051c4e0bc3ffff000000000,[0x29010399e240460,0x104ac238f132000,0x4c4408ae1c4e0,0x2904f0c0f119900,0x2a1a678a1119c80,0x380450b4cc22c60,0x38803304b123100,0x2a1a0798903c460,0x2143013cc71c500,0x2922640c500bc00,0x28e303a1a6209e0,0x88053c50c1ac80,0x32025140ee1c480,0x1a1a2798b03a480,0x30627100ae23060,0x394861c50d0bc40,0x1022e399650a180,0x8071430a732c40,0x2150d19e0178220,0x11c040c4cc1aca0,0x13104300a13b860],[12867,18,14,6,2,300,1408,38,703,692,1676,1824,1712,9,1436,49,1468,2072,12863,948,29,57,65,944,2104,1728,707,61,21,33,25],[0x73d714c18a694c81040720c202012c3,0x745f05b12a6a0c71040520c20404307,0x5b9af6422a49d062906208018404907,0x7460f62d2a6a0c53906208020208398,0x741914bd6a69cc82906208020410278,0x6be2e82d8a49d061040520c18412078]),
(0x8878c8f05c051c7fcbc371b8000000000,[0x2903013cd141c60,0x88c5044e91a880,0x415c3310510c000,0x308ae3a50301020,0x1054849dd132c00,0x410e628c510bc00,0x1022e099654a140,0x11825045091a880,0x822911964515c0,0x2a1a678a1121c60,0x89890196850dc0,0x814849dcc32c40],[8771,12859,18,14,704,6,2,1408,38,292,1676,692,703,9,1280,1824,2060,1436,65,41,2084,1304,832,21,948,57,45,61,1700,2108,707,53,25,1088],[]),
(0x8788c8f05c051c7fcc3b71b8000000000,[0x9c581a2a0a500,0x140d1005c851d20,0x408b0238f109800,0x41c440bcd02c460,0x88c5044e91a880,0x40cc1054849dc0,0x194eb419e088480,0x29e201910f0b440,0x1a1b1399e028480],[8771,12859,18,14,684,1420,6,2,38,292,692,703,1280,9,2048,1676,1824,1700,41,1692,320,1432,65,1080,2100,808,29,1600,33,25],[0x6460e6a92b79d062906208020410287,0x5c5f0639aa4a0c71040520c17014107]),
(0xcf00201f078043c7c07f9feff000000000,[0x9c461941024500,0x41073148310401,0x414e3310510bc00,0x390c8114208c060,0x40467100d12b880],[323,12863,1852,1068,1440,1064,42,1060,38,26,22,18,948,1680,10,6,2,13,1792,1084,703,1536,29,1936,1592],[])]

set_option maxRecDepth 9999 in
private def da_17_6 : Ds := [
(0xa878c8f05c051c7fcbc37138000000000,[0x104a9238f132000,0x300ae2250309c40,0x100c3384a944480,0x415c3310510c000,0x1a1472145009800,0x1054849dd132c00,0x1250b328f10b800,0x1022b305c451520,0x2910638c510bc00,0x19684b8ea0b040,0x119654c4ee0a800,0x1c50d21e02299e0,0x804b34545491c0,0x1002989968515c0,0x291061b44f09c00,0x88115992351dc0],[12867,18,14,6,2,300,1408,703,692,296,1280,1676,9,1824,1856,1700,940,37,1304,1704,1692,45,1964,41,679,804,57,1464,21,956,25,1596],[0x8c1ee6b16a4a0e62906208020a04907,0x8c1ee6b16a4a0e62906208020c05107]),
(0x18788c8f05c051c61cc3b71b8000000000,[0x3248e1a84c0ac00,0x1916861e2d2bcc0,0x300440ad0e2a460,0x1054849dd1040c0,0x1002981a2772140,0x195f1219a75a180,0x104ae240d141c00],[12867,18,14,688,1548,6,2,46,38,292,703,1280,692,25,21,684,9,1824,1676,41,1836,1692,1560,49,1344,1700,2100,57,2104],[]),
(0x28788c8f05c041c7fcc3b71b8000000000,[0x2144d0bcd13a060,0x40cc1054849dc0,0x140d1005c851d20,0x3248e1a84d0ac00,0x1054849dd134000,0x390c828c510b400,0x57030943495c0,0x1942f1351139880,0x1a1a2290070bcc0],[12867,18,14,684,1420,6,2,38,292,703,1280,25,1080,1332,1700,1304,1952,9,812,824,41,1692,1432,820,21,1984,12859,57,33],[0x8c1ee6b16a4a0e62906208020e10287]),
(0x49708de100787c07fc47a1f0f000000000,[0x188d02bcf10a000,0x291235222e32ce0,0x315072244e0ac00,0x21da32984a0a400,0x466388b144080,0x3162b3914370920,0x2922e31d6350920,0x314eb8914870d20,0x10464881103bcc0,0x218eb2a12370220,0x218ab3c52372140,0x418a32440e12c20,0x100902c4e61a020,0x29928501cc22ce0],[12867,22,18,812,1424,10,6,2,38,8875,804,436,25,1664,699,1296,41,1332,1700,1308,1952,1068,45,57,1344,65,1964,61,13,1464,53,29,707,33,1592],[0x5a5cf5320d8a0e520c4101820a00a71,0x8c1ee6b16a4a0e520c4101821001071,0x845ee6ad8a4a0c2080a419c20c01271,0x8c1ee6b16a4a0e629062080212051b0]),
(0x59708de100787c023c47a1f0f000000000,[0x3156921d8072140,0x218ab4a14071d80,0x38468100d12c080,0x21567619514a1c0,0x40467100d12bc80],[707,46,38,22,18,812,1552,804,10,6,2,436,25,1296,16959,1588,13,49,1664,1568,41,2076,1596,960,1708,16955],[]),
(0x10879c8f05c051c5e0dc371b8000000000,[0x9484b86c0acc0,0x410a230c303c400,0x896851dcc34400,0x20c100bcc7444a0,0x59990145c150120,0x19430044c720900,0x221b1199e0284e0],[8771,12859,18,14,704,6,2,1536,42,38,292,9,692,703,21,1676,1408,1824,2060,1564,45,948,2084,25,65,304,1432,1968,2080],[]),
(0x51709de100787c023c87a1f0f000000000,[0x219405a12e2b0e0,0x218ea2b2284b960,0x38468100d12c080,0x314eb231404a1c0,0xa0af3c46611000],[12867,22,18,816,1552,10,6,2,42,38,8879,804,25,436,13,1424,45,1664,1460,699,1700,2076,1072,1588,1472,1596,1824,707],[]),
(0x84741b03ac049c7fcdc14ea7000000000,[0x1048e1bcf12a000,0x240d11a1a749540,0x411e628c500a400,0x391c628c510c000,0x80e41146e34500,0x3116588c4a0a400,0x386002888e44460,0x20a4088ef34460,0x311638a1a150920,0x222271982912800,0x1c0cc221a751520,0x2a1c379c510c000,0x8224114ce3bd00,0x20e30321a550920,0x88a7044ce23c60,0x20cc1444092a840,0x419e788c490a8a0],[8771,8767,38,14,548,12859,6,2,316,1676,300,1408,17,9,2060,1920,1292,65,1688,703,2080,1692,41,1312,1792,1956,1088,696,1984,1940,33,1084,707,61,29,21],[0x8c1ee6b16a4a0e62906208021401078]),
(0x878417039c051c7fcc398ec7000000000,[0x104af2391131c00,0x40146488af1c080,0x2222628c4a0a400,0x11c24400d02c460,0x11a047200f0c4e0,0x11de3818110b900,0x21462444ea32420,0x1a0379c2c43840,0x388ae240d10a000,0x191062c42a124e0,0x30823044e823ca0,0x8811340ae3bd00,0x2a062244e902820],[8771,8767,38,18,14,676,6,2,320,1420,692,21,1676,1920,1692,1292,61,699,1956,1312,57,45,41,9,2048,65,1728,960,707,12859],[0x845ee6ad8a4a0e520cc20802140100f,0x8c1ee6b16a4a0e62906208021601158,0x8be0e5b1aa4a0c72906208021601198,0x5c60f639aa4a0e62906208013818107,0x6c60f7316a4a0e6290620801801c007,0x7422f6356a499071040520c19c1d007]),
(0x8f042863c602f07fc878e673000000000,[0x188e82c0910bc00,0x1a005104f0244c0,0x1a1f03814411520,0x3bd1112c6449540,0x16060906e44440,0x188e8240af0a400,0x219e8284f11b840,0x440f11346150120,0x315a38900b43820,0x1a22111ca932880,0x1c0ef4444150120,0x13d103c46451520,0x8228340ad1b840,0x440ec1346050520,0x41e051c44a0a400,0x41c441c4c90a8a0,0x292203b90b0bcc0],[8771,8767,38,18,10,2,420,192,1424,700,1664,699,1288,13,2056,1948,1928,1696,1432,448,41,2048,5,2080,61,1308,696,956,29,65,33],[]),
(0x93841b03ac049c7fc6394ea7000000000,[0x88901b8d1014e0,0x88a6440713bc00,0x9de411811440a0,0x4ce23ce8124a0,0x1a2252184a0a400,0x20e2d4196748940,0x312038a1a150920,0x20e2b321a549d40,0x20d2551d6d89900,0x20e2b321a550920,0x116083bcd10b800,0x399c480c4d0b000,0x40de48996248540,0x3220488c4a0a400,0x16067202c3bc40,0x2a1c478c4c0ac00],[8771,8767,38,14,548,12859,6,2,320,1420,316,17,1676,1312,2048,1428,707,2084,1304,9,1920,832,65,2076,57,41,61,1340,1844,1440,1940,1836,1956,703],[0x845ee6ad8a4a0e53106208021601078,0x83e2e62daa494c83906208021601198]),
(0x9b041e03b8043c7fc2791e8f000000000,[0x188b0238d109c00,0x4082700cd12bc80,0x316048a1a350920,0x10c28380d12b880,0x4b023cc91a040,0x2922d4196748d40,0x188080c48f3b8c0,0x29103344e90a840,0x395c08906d12c20,0x415e48996248d40,0x3082800cf12c080,0x322008946a12420],[8771,8767,38,18,676,12859,10,6,2,448,1424,444,21,1680,2048,13,1920,1312,41,2084,1436,1296,699,1340,65,2100,1304,952,61,832,1792,57,1084,707,33,25],[0x7c60e5b58a4a0c520c4101c21601071,0x7c22e6356a494c820c4101c21601131,0x8c1ee6b16a4a0e629062080218011d0,0x6c60f7316a4a0e6290620801821c00f,0x7460f5b58a49d06290620802121d00f]),
(0x9584270383831c7fc539f0f8000000000,[0x11c26014911c100,0x887023ca63c400,0x40d454904d0ac00,0x88117a20649d40,0x20e274384d32ca0,0x10226821e93a820,0x20e20720ad32ce0,0x886f224e831400,0x1046f240c53c400,0x38de5310510b800,0x38e06290510b800,0x7862c1012751a00,0x2920688c4e0b400,0x104e6044702bc80,0x311e588c4e0ac00,0x44c821e549d40,0x39a037944e0b000,0x40827044aa22460,0x106233809043ca0],[8771,8767,38,14,6,2,292,320,1420,564,699,1280,9,2048,1948,1696,2068,1920,1684,61,2076,1432,41,704,2104,65,1816,12859,1720],[0x8c1ee6b16a4a0e62906208021a01198,0x5c60f639aa4a0e62906208012e18087]),
(0x9e04330383819c7fc0f9f0f8000000000,[0x20c26138102c4e0,0x29823008913bd00,0x89f10220651520,0x4f03248512060,0x3916188ccd438a0,0x190a0340ee14420,0x298231381123ce0,0x21e05198510b800,0x10506044aa3a480,0x20e2581c4e0b400,0x13d100c40551920,0x3162479c2b13800,0x1410f0c40351120,0x408270446a32480],[8771,8767,38,22,14,6,2,292,320,1428,828,1676,1920,9,1280,699,2060,41,1692,1940,61,1312,576,2052,1804,1440,65,1436,1720],[]),
(0xc6074170c9c051c31c63bf1f8000000000,[0x28ccb3820120900,0x20c50014f130500,0x21587599a884460,0x100c70a0912bc60,0x2922638c500b400,0x28e2d4120258580],[579,12863,46,38,292,6,1284,2,18,14,684,692,1676,21,9,1548,1844,1280,1944,49,1964,1084,1568,699,1728,316,33],[]),
(0xc60f41e0cb8043c23c47be1f0000000000,[0x188ae33ce804420,0x221232984c0ac00,0x414e3310510c000,0x8927521d11bc00,0x18447880a9228c0,0x298e822c500b400,0x39410121a130c80],[12863,22,18,820,1680,10,6,2,46,38,420,707,1280,812,13,25,1572,1552,49,1820,41,1952,1700,948,1324,1596,1728,703,65],[]),
(0x20f00e86cc6043c1cc39978bc000000000,[0x80461b9102c480,0x214e61b8510bc00,0x1a0e4114248c20,0xd06088b1240e0,0x310232804e3c500,0x389a878d8489560,0x5678186942840,0x1890f8c0e060560],[8771,12863,18,10,2,46,38,164,1280,428,699,692,5,33,1544,13,2056,2048,1680,448,700,21,184,25,1692,49,1568,29,1688,1088,707],[]),
(0x21580e70c83829c3e07c18ec7000000000,[0x38404288d01c500,0x2023124cb230a0,0x887023cb139800,0x195a78b90a32480,0x3920628c4e0a400,0x101f10a20759980,0x4158458c4a0a400],[8771,12863,14,6,2,320,1676,552,46,300,33,699,1536,548,9,38,17,1292,1696,2048,1688,2076,2068,564,1724,25,2084,707,41,29,49,2104],[]),
(0x29583270383829c31c439f0f8000000000,[0x40d464904c0b400,0x887023ca63c400,0x195b159d88219c0,0x1003043e2749940,0x3986223cb103820,0x32061224ed12c00,0x8226821ea3a440,0x10527515e804600,0x394811c10e03040,0x219878a1cb2b460,0x215b11a1c658180],[12867,14,6,2,38,8875,292,12859,564,1676,33,560,17,9,684,1556,1280,703,812,1688,1548,25,1944,1076,828,1444,21,1312,952,1856,1852,707,1324],[]),
(0xa780d70c9c07fc31c43a8f07000000000,[0x9a040086e3bd00,0x104b02391139800,0x314871a0510ac00,0x11a03720f10bc00,0x2917119d8849940,0x291311a14661d60,0x400430b0cf240a0,0x11de3720d10c000,0x398430a40e244a0,0x1ace84b0ca234a0,0x1de3720d013420,0x290c71a84b0a400,0x104e334500238a0,0x195a75a50c228c0],[12867,18,14,6,2,688,707,680,21,1600,1308,1816,1568,812,1548,932,1068,45,2088,1292,1828,1832,1964,824,1572,703,37,9,1852],[])]

set_option maxRecDepth 9999 in
private def da_17_7 : Ds := [
(0x20470db0cac06e029c53a4f27000000000,[0x190d059d8848140,0x191514a1875c0c0,0x1046f239072c400,0x380442846e34500,0x411e628c500ac00,0x22ce6831311a140,0x418821c4ac0ac00],[8771,12863,14,6,2,308,1664,46,556,38,548,17,1292,9,25,1548,699,316,29,1308,2080,41,2068,1560,33,49,312,1568,2076,1600,1964,21,1828],[]),
(0x20780d70c9c061c31c63a8f47000000000,[0x3088e1bcf10a000,0x408e50047134080,0x28d9159da44a140,0x28d01224cc3ac00,0x2290d1a56589d80],[8771,12863,18,14,692,1676,6,2,46,684,21,680,1292,38,676,1548,699,1688,9,2048,33,29,320,1568,1792,49,1308,1828,2084,1844,1964,41,1972],[]),
(0x21b00de0cb8013c23c47a1f0f000000000,[0x299a061d6922900,0x3082800cf12c080,0x2290c2a627599a0,0x40804184b13bcc0,0x2162b3b14d4a0c0],[8771,12863,18,10,6,2,448,1680,46,684,38,676,21,1296,13,699,1552,25,2048,1696,41,1308,49,1560,1920,1336,2072,1724,832,29,1084],[]),
(0x2878317039c061c51c8398ec7000000000,[0x2912251a2b1b500,0x400430a4ef240a0,0x1950b044c1208e0,0x192276b0c92a960,0x191868a1692a8e0,0x10224720cf0c0e0,0x290c71b04d0ac00,0x8a248180f438e0,0x1062579cd003900],[12867,18,14,692,1676,6,2,38,8875,676,21,688,1548,703,1292,1688,812,25,1564,12847,940,29,33,1312,41,312,1856,45,1956,53,1852],[]),
(0x1287308f85c051c400dc3ff78000000000,[0x2218728c5009800,0x886c214e8044c0,0x30805090f11b100,0x31073148310401,0x419e1808b123860,0x29e0c434cf1c480,0x61d6448c4d0a800,0x41487198510c000,0x31c359cca12420],[307,12867,816,1976,707,18,14,6,2,700,2060,1328,1932,21,1432,1792,1816,9,37],[0x8c1ee6b16a4a0e62906208021c01478]),
(0x120f32878c601cc0c05e3fff0000000000,[0x398a3230500a000,0x80d1424ac12c60,0x315841a05109c00,0x315914100238c20,0x118653840c44480,0x38e0243ccd244a0,0x808c2a5111b840,0x188ac2251103c20,0x30600438f122ca0,0x621270342b1a840,0x6212612c6a0b400,0x621261ac510b400,0x10c0c0b4d1424e0,0x2150233c111c0e0,0x219ec2a8703b840,0x21dcc2a83033c00,0x11d261a82f63400,0x21dcc2a8cf0c000,0x29dc8244d00bc00,0x19275046b63840],[435,12867,18,10,2,444,184,13,5,944,420,707,1792,2076,1928,816,2072,1692,1808,1432,2080,1936],[]),
(0x12633227896034c200763ff9c000000000,[0x209c838c100c4c0,0x31073148310401,0x3002510c91430e0,0x1960c3b48f44440,0x98ec2246e2c400,0x1a1ec3b4d0144a0,0x10224418a33b020,0x615664248d0a800,0x221cc3acd10c000,0x996301d9123900,0x808c3a4512b8c0,0x1127638aa0acc0],[307,12867,816,1176,560,703,432,10,448,2,1328,1808,5,172,1424,1928,184,2056,960,13,1672,1816,2108],[0x8c1ee6b16a4a0e62906208021e0145c]),
(0x2427450f423c4003fcdc3b178000000000,[0x21c30021a5188c0,0x188d1010253a1a0,0x2802730868245a0,0x290c24342303ce0,0x1a1b0299c2200e0,0x21de2718b11c100,0x35073148310401,0x1a221718af240e0,0x196027189143ce0],[311,12867,564,14,1568,6,2,300,9,292,21,707,2060,1408,1072],[]),
(0x13703227896034c200763fe8f000000000,[0x31073148310401,0x384461b8b124000,0x404112146231d80,0x39a050bc111b840,0x4e4130d128d00,0x39a041b8510bc00,0x80ec1acb144080,0x18a2c3b48f2c100,0x299a763d0a12460,0x219676390a0a400,0x822c3acb023900,0x92050444b1b8e0,0x60d654088d0a800,0x620050a46b32880,0x10c2603d102a8e0],[307,12867,816,1176,432,10,699,176,2,192,33,1928,1792,37,1672,16563,960,2056,13,2052,1212,1208,1816,17],[]),
(0x24634527429c4003fcd63396c000000000,[0x10c0e0c0a43b500,0x6986b1288f09400,0xb502180e6244a0,0x1b5061148e09c00,0x21ca610c2d44400,0x19de42c0ce14500,0x35073148310401,0x11611419c419de0,0x1a08e3be2681440],[311,12867,436,10,1568,2,172,5,164,21,707,1072,17,25,1940,2076],[]),
(0x2478450f423c4003fcdc30f78000000000,[0x6956430c4f0a800,0x214f1308201a1a0,0x35073148310401,0x10083321a53c420,0x221a628c4e09c00,0x214663a1ae0c400,0x1022d8192859c20,0x2922d79d4e1a0c0],[311,12867,1984,1568,1072,18,14,696,6,2,21,1932,707,1804,9,2048,1944,29,25,1964],[]),
(0x24d8457143c44003fcc3a4f47000000000,[0x6920628c4b0a400,0x188b13102801da0,0x394c3204516a000,0x691e530c4b0a800,0x691c538c4a0a400,0x4082601cb123860,0x40827014d124060,0x2192059cb16a860,0x40827018b123c60],[311,12867,308,6,1568,2,14,316,17,312,9,2048,707,1420,25,29,1072,21],[]),
(0x12333079878043c400e1bffcc000000000,[0x94063a18314480,0x19dc51183144000,0x21428618e204460,0x406001bc513b8c0,0x31073148310401,0x406003b8cf14460,0x41dc61bc510c000,0x2902202ce964460,0x195c71110b04420,0x80461bcae428e0],[307,12867,176,2,944,699,26,432,10,18,21,676,1152,1944,1464,2056,1800,1724,1088],[]),
(0x24731b18ac029c09c93bffb8000000000,[0x1046f239072c400,0x21c500b0a019900,0x3910530c510b000,0x3c04c2ad1123860,0x40444014713bcc0,0x19da56020642c80,0x240d11a16561da0,0x3a0500b0a61c480,0x1a165640cd228e0,0x3212488c4d0b000,0x3922540c500b000,0x2888f1c50709800,0x104042c50e33c60,0x20d01344ec03440,0x31c60244ac12c20,0x1904c0c0c5444e0,0x190ed819455a180,0x62d113b48a34060],[8771,12863,14,6,2,292,1152,556,1420,564,17,2060,691,1696,1072,1820,65,1724,1176,9,2076,2104,49,812,1676,1200,1952,1600,2108,61,707,21],[0x5c5ee6c18a4a0e62906208020211198]),
(0x278317189c031c11ca3bff87000000000,[0x206f240c70b040,0x104ae23cf132000,0x29d021900c34420,0x888f2b90734400,0x121c38182f044e0,0x41c03104b034480,0x62d093b4aa24060,0x11a0379c2e44400,0x21ccc12220184a0,0x2150b89da219980,0x62d093b4902c460,0x1188f1a22701420,0x29c60244cb13020,0x2a061244cd03040],[8771,12863,18,14,676,1164,6,2,684,692,1420,21,691,1696,1436,1836,1676,944,49,320,37,1972,65,1176,1828,61,57,9,707,1956,12859],[0x4c60f535cc5a0e62906208017e14087,0x4c5f07354c59d062906208017e18107]),
(0x12ac30f18f0007c00cc3bff53000000000,[0x41c8060471308a0,0x91e6140ee04500,0x4180c0b4902c4e0,0x29c461b49162500,0x31073148310401,0x20c2c02cee2c4c0,0x3882c024912bc60,0x218a81c0510ac00,0xa1c61407123c00,0xa1c723c7004440,0x110e028d110b0c0,0x299243ac4d64460,0x4441c0ae444c0,0x28da43ad1132580,0x299281b44b3c580,0x80c823c713c040,0x619281b44b3a8a0,0x61d682a8cd22460,0x21c723c7012820,0x21c61406f22820,0x619242a86d3ac40,0x2b0873250b12860,0x419e43c0510b400],[435,12867,304,1160,2,192,1072,699,16691,560,21,1696,440,1808,2064,832,1928,684,29,1180,1800,692,1424,13,1688,316,1420,2080,1088,1948],[0x8c1ee6b16a4a0e62906208022601534]),
(0x12b830f18cc019c01cc3bff47000000000,[0x99f10160811dc0,0x104901bcd141c00,0x3148819c510b000,0x121c481c0f34420,0x985404861c0e0,0x31603710510ac00,0x61d682b4c922860,0x40de5390510b400,0x88901b91131400,0x82251209033ce0,0x291c688c4b0a400,0x21c733cb00a840,0xa1c733cb004440,0x191472b4c962d00,0x3062c10070238e0,0x61148194eb32400,0x61c861a8ad0a400],[563,12867,14,548,1164,6,2,564,816,703,556,1432,17,1676,1952,1072,1812,676,1180,1692,1728,2072,824,1428,2092,1816,956,1696,49,696,29,33,1928,1344],[0x8c1ee6b16a4a0e629062080220014d8,0x8c1cf5b1aa498a83906208022001538,0x8c1ee6b16a4a0e62906208022201558]),
(0x139830f18f0007c01cc3bfe67000000000,[0x298e24406d03020,0x88c02bc713c100,0x1904c0acee344a0,0x314871a0510b000,0x3a02c124d123c60,0x3220329c510b400,0x398310304520d00,0x61d681b48a324a0,0x298682341162ce0,0x2216019ca934580,0x615263ad0d1a880,0x615261b48a3ad00],[563,12867,30,22,14,6,2,1084,568,33,1692,1060,2068,25,1420,1684,1836,707,1164,1920,1948,1796,1472],[]),
(0x1278317189c031c01ca3bff87000000000,[0x28980204c33c500,0x11de87161101820,0x394861a0510b000,0x121c479c1034420,0x20e272b049434c0,0x31073148310401,0x8805444cf1c080,0x28c3103047220c0,0x122270809033ca0,0x822579d0e140c0,0x104af240d141c00,0x88083c4702b880,0x89c58a0d03bc00,0x191406150b3a4c0,0x1a047204f0a8e0,0x1de3720d012820,0x1a0479d0a13820],[563,12867,816,18,14,6,2,676,1176,692,684,21,1676,1420,703,944,2076,1072,1816,1696,1820,16819,1724,1164,1944,53,45,320,1828,49,65,37],[0x7c22e6b14b4a0c539062080220014d8,0x7c1d1531ab499053906208022001558,0x7ba115312b698a83906208022001598]),
(0x13b031e18b8023c03c87bfe4f000000000,[0x188b023cd10a000,0x188cf2b91109c00,0x2216369e2c2a4c0,0x3950622c4c0a400,0x3082800cf12c080,0x2922d3992860d60,0x188080c4af338e0,0x3882800cd12b880,0x415e08902d12460,0x316088904d1ac20,0x39503310510b000,0x188050c50f3b880,0x320a1244ec13460,0x29da36450b32480,0x29da15a0c924580,0x3a0812c4c91b040,0x188060c4f0438a0,0x398a32440c12c20,0x188050c4f033880,0x2154b41da660120,0x104f023cc91a000,0x4082700cd12bc80,0x41541610ed32400,0xcce444e511020,0x291033c4cc0a440],[12867,18,10,6,2,703,676,1168,684,1424,692,21,1680,12859,1436,1952,1076,1472,1432,940,49,1464,832,1956,25,2100,33,61,1792,691,29,1072,448,707,1724],[0x73e115312d598a720c4102022001471,0x7460f5b12d518e520c41020220014b1,0x745f04b16d51cc520c4102022001531,0x8c1ee6b16a4a0e629062080224015d0]),
(0x2878317189c021c11c83bffff000000000,[0x396061904c0a000,0x2910b01da230460,0x2144b0b0c81c4e0,0x104b02391139800,0x41c25130d124060,0x121c48182f044e0,0x3a0a02406c0c440,0x19c0b41982204a0,0x29da06187142c80,0x2144d0b0d141c60,0x320a023c6d14420,0x1de3720d012420,0x3982302c512b880,0x21dc81944b09800,0x214c11c4ed12c00,0x12025044d023c60,0x2922638c4c0ac00,0x11c24044d01b8a0,0x4120538c4c0a400,0x1998169ca922d00],[12867,2,6,18,14,38,707,1688,828,2096,1568,824,1836,25,57,1564,21,1432,1088,61,53,1972,320,45,49,9,703],[])]

set_option maxRecDepth 9999 in
private def da_17_8 : Ds := [
(0x243c4467407c4003fcf8387cc000000000,[0x398ad2404e0a000,0x9c62280c8245a0,0x30a200a1a728c80,0x1b50511c8f09800,0x2b50321c4e09800,0x188872bc0a444c0,0x31c2e03e2280d00,0x35073148310401,0x4186e14220385e0,0x320902be23389c0],[311,12867,948,26,1568,18,10,2,444,21,696,13,707,1072,5,2072,2048,1808,1928],[]),
(0x240f44d9429c4003fcd63e193000000000,[0x2b50321c5009800,0x198512902801da0,0x390cd2bc500a000,0x9c4028cc8245a0,0x1b50611c8e09400,0x35073148310401,0x385c44006f2c440,0x4146614031238e0,0x2190d3ac510c000],[311,12867,948,1568,10,2,188,13,440,5,1072,707,1948,1800,25,1812,1920],[]),
(0x24554467407c4003fcf8355cc000000000,[0x1b50609c9011400,0x1b50511c8f09800,0x2a1a008867244c0,0x2b50321c4e09800,0x30083388ad0c500,0x98911006d41ca0,0x35073148310401,0x41c222bc9134060,0x1190d1a8ef24400,0x41caf240c370620],[311,12867,948,1568,2076,17,824,1,707,1072,5,9,2068,2052,21,13,1944],[]),
(0x24c34467407c4003fcf8279cc000000000,[0x1b507110d009400,0x35073148310401,0x184e60145143480,0x1b5051188f09c00,0x38c44098116a0a0,0x41a0019caf14480,0x2b5032184e09c00,0x40dc0288903c4c0,0x398a223c111b900],[311,12867,1072,1568,26,18,10,2,956,696,29,5,707,1408,21,1944,1816],[]),
(0x24a344d9429c4003fcd62b993000000000,[0x309a71a03029000,0x35073148310401,0x1910d008c12c4e0,0x184e50185143480,0x3906f1350609400,0x1148d41c23044c0,0x2206113cd1040e0,0x41023040af34440,0x3950d1a8510b800],[311,12867,1072,1568,10,2,188,5,440,21,29,448,25,707,2056,1920,1936,13,1080,1800,2064],[]),
(0x245c446747844003fc87b47cc000000000,[0x394c82404d0ac00,0x35073148310401,0x10d040b4e6044a0,0x810629c7024440,0x2051113460298e0,0x1b5051188f09c00,0x41c411c0cf2c400,0x18a247190f0a800,0x1848e3a1a501840],[311,12867,1072,1568,10,2,444,13,184,17,25,5,192,707,2048,2076,2068,21,1080],[]),
(0x20878c8ec5c05e051ca3b71b8000000000,[0x214500bcd141c60,0x20cf02a5e060960,0x41482198110c0e0,0x1054849dd1034c0,0x215071ac500bc00],[8771,46,8883,18,14,684,704,6,2,1664,38,292,9,21,703,1324,1548,2060,1280,1692,2084,1088,1304,1972,2080,25,61,41,707,49,832,2104],[]),
(0x2887b08e35c05e06e09c28f47000000000,[0x104ab238f1020c0,0x380440a50b1b4a0,0x191464a22f81ca0,0x19d862144a0a400,0x28cef2422851920,0x19b15a18209dc0,0x98859dd10b4c0,0x195b0391e250520,0x190ab799503a120],[12867,18,14,6,2,308,1664,38,676,699,1292,29,304,9,1692,940,1536,1444,1324,1344,41,1560,25,1824,21,1080,707,1724,1328,816],[]),
(0x2078217079c061c51c6398ec7000000000,[0x11c03345012b880,0x408e50047134080,0xa003124f02bc80,0x895e440c4a0a400,0x2162b1a1a649d40,0x9a05720ef14400],[8771,8767,42,38,18,14,676,6,2,320,1676,21,688,1548,9,699,33,1420,1920,1564,2048,1688,45,960,1440,1956,25,61,707,1840],[]),
(0x213821b07ac031c49c5394ea7000000000,[0x100a4404ef34460,0x38e05310510b000,0x234c91a19151560,0x2a1c67902d04440,0x104ce3be2801600,0x96023cc3741a1],[8771,8767,42,38,14,548,1472,6,2,316,1548,17,692,9,699,25,1420,33,1696,1812,2048,1564,1676,1432,45,1920,804,1084,1560,1440,1940,2076,707],[]),
(0x21b021e07b8013c43c4791e8f000000000,[0x4082700cd12bc80,0x2a1866916754520,0x3082800cf12c080,0x310024146a3a420,0x5aa28624866c0a0],[8771,8767,42,38,18,676,1472,10,6,2,444,1552,21,948,13,699,25,1424,33,1820,45,2048,1696,1920,1068,1560,1440,1084,707,1680],[]),
(0x1278317079c07fc41c2398e87000000000,[0x48f2c0c710d00,0x220490acc019ca0,0x104ae23cf132000,0x290291311119cc0,0x20cad4312759940,0x41603390510ac00,0x291275197143060,0x2acca2311119d20,0x20cb16216749940,0x104e4018ae44460,0x20d825a22a2a4e0,0x2910c1c56248540,0x11a05720f10bc00,0x191474996f2a180,0x3a02502c5124060],[12867,18,14,6,2,680,707,1472,21,1084,1312,1840,1564,1292,33,804,61,1960,25,1956,1088,37,1064,1944,1720],[]),
(0x2078317079c061c51c2398ec7000000000,[0x88902bce644400,0x408e50047134080,0x2906d4316049d40,0x2915149dab62060,0x195474997123500],[8771,12863,18,14,692,1676,6,2,38,676,21,688,1548,687,33,1292,940,1564,29,1688,320,2048,9,2080,2092,703,45,2096,1972,1956],[]),
(0xa078320f39c021c3e07c18ec7000000000,[0x8218758c4a0a400,0x2144d0bd1131c60,0x10503044cb2b080,0x3148819c510bc00,0x40d84595a150120,0x890b03a2661e00,0x221e91962669d40,0x401414898458e00,0x1950f245a750920],[12867,18,14,6,2,46,38,676,707,300,33,1536,9,21,1344,820,1292,1816,2076,49,1708,41,956,1076,53,703],[]),
(0x2278317079c061c51c2398e87000000000,[0x20d0c2b52658140,0x28c2b124f121900,0x20d5149dab620a0,0x2310d28d4758120,0x3a0440ac102c460,0x308054048f3c460,0x48d866a22a2ac80],[12867,18,14,692,1676,6,2,703,688,1548,21,680,1312,1068,33,16955,1060,1688,1564,804,1292,940,12839,29,25,2108,45,37,1088,9,320,1844,1972,41,1720,2096],[]),
(0x2878317079c061c51c0398ec7000000000,[0x390c828c510ac00,0x1941112c2621d00,0x400e4088d11c0a0,0x2158a1a1a758120,0x290695c5a762140,0x1062579cd003900],[559,12867,812,38,1344,18,14,676,21,688,6,2,1548,1816,1292,820,25,703,33,29,940,1564,1676,1312,1068,1956,9,2084,1844,41,320,1840],[]),
(0x29b031e07b8013c43c0791e8f000000000,[0x2a4ea219a860160,0x3082800cf12c080,0x2ad2051c8c33500,0x215474a1865c5a0,0x188b0238d109c00,0x2a18d3116750120,0x4082700cd12bc80,0x599b149d442a180],[12867,18,10,6,2,38,8875,676,1680,692,21,688,1552,12863,1296,33,1696,29,13,41,1340,25,1304,832,1844,687,1692,952,1724,1312,1084,45,707,448],[]),
(0x2427460f443c06079cbc3b0f8000000000,[0x391a530c500a000,0x388b1011a608d00,0x88f1280861b500,0x9cd1401a3110a0,0x41440234663c420,0x41862234ee09400,0x35073148310401,0x19a227a0ae240e0,0x190cc43e07895c0],[439,12867,14,560,1548,6,2,300,292,9,296,17,21,1824,1948,820,1408,1152,2080,707,41,1940,1468,2108,1280],[]),
(0x24a34627449c0307ccb62b8ec000000000,[0x314671348e0a000,0x90c268cf1400a0,0x3146811c910bc00,0x32023280f113480,0x31067120b10c000,0x9da230ca824400,0x48d428d13a4a0,0x80a43a4ca445a0,0x10d0c33e27815c0,0x9d235940a245a0],[439,12867,12863,820,1548,2,168,1280,164,1544,172,432,5,10,1152,13,1816,699,1168,33,2072,828,1812,1944,1308,1184,1472,448,17,29,21,2108],[]),
(0x25834687461c0c073c9e0f8bc000000000,[0xa064694c0144e0,0x31068114f10c000,0x31c24188b143400,0x9cca145a441400,0x190e11140f34500,0x2142e041061c440,0x35073148310401,0x215c78bd101b040],[439,12867,12863,436,10,1556,2,168,1552,164,1280,172,5,1152,18,688,13,1408,1824,2056,1472,1064,1928,2072,1800,699,21,1336,700,1308,1340,33,1080],[]),
(0x243c4467407c3004fcf8387cc000000000,[0x119a141c0323ca0,0x284443b4d140c00,0x4186511c910bc00,0x94660110d144e0,0x4ed32511240a0,0x21461125116a800,0x290ed324510b800,0x35073148310401],[439,12867,12863,26,944,1560,18,696,680,10,2,21,1288,5,1084,13,1076,1928,1416,703,1952,1168,1152,1984,1192,1296,1408],[]),
(0x2554459941e400c7f0e195733000000000,[0x19c413408d024a0,0x194023851134080,0x19cc0684a824440,0x101a6404642c4e0,0x35073148310401,0x208d140ca1381a0,0x31c601388943420,0x419a0284e414460,0x31028034a23c460,0x214070b4481bcc0,0x1d05340511b820,0x2202090713bca0],[439,12867,2,176,1536,1084,952,33,704,9,5,2076,1824,1940,707,2060,684,21,572,29,17,25,1820,1296,1288,1936,13],[]),
(0x254c4587407c0c073cf81673c000000000,[0x8069440c4395a0,0xa1a4114d138c00,0x380a6091101c440,0x35073148310401,0x4083100ce4694c0,0x398a32344e0a000,0x30ce50810d24440,0x291013406e044e0,0x21467141110bc00,0x40c2a03cc4115a0],[439,12867,18,688,1552,10,444,428,2,13,192,21,25,1928,1824,33,707,2048,1952,1288,2076,5],[])]

set_option maxRecDepth 9999 in
private def da_17_9 : Ds := [
(0x24b8473143c401c7e0c3a8e67000000000,[0x1a0470b411310a0,0x18470a0702c480,0x1b40a42ce649480,0x21d716a14619520,0x3950a301a120860,0x310f128c4d0a000,0x119c78140f0c500,0xa1f101e05119c0,0x21528518713ada0,0x2986123ced12c00,0x89d8470c4a0a400],[567,12867,14,552,1292,6,2,304,1536,556,548,9,17,1420,1164,1824,1944,1088,2080,8879,1308,2072,952,1340,832,21,1336,700,703,12863,2092,29,2084],[]),
(0x24d8457143c401c7e0c3a4f47000000000,[0x414470807034480,0x21d0a281a2184c0,0x1b5482162b3a4c0,0x3904d08d00344a0,0x1062c40207799c0,0x220110b447198a0,0x1a0470b411310a0,0x21928514f16ac60,0x20e2931541589a0,0xa19179e06101c0,0x218571a0f0c440,0xa18681df113800],[567,12867,14,552,1292,6,2,304,1536,556,548,9,17,1420,1164,1952,1820,2068,1088,1304,1824,1336,699,2080,1472,932,1076,2084,320,952,1468,29,1332,25,704,1208],[]),
(0x2507450f423c0e071cdc1f178000000000,[0x111a3094c0444e0,0x1048d180e534500,0x39526190500b800,0x390c828c510c000,0x415461904f0b800,0x31567190500bc00,0x8c909d63895a0,0x35073148310401,0x290718218671de0,0x21471619c081de0,0x3886d2202534400],[567,12867,18,14,688,1548,6,2,296,1280,300,292,9,21,1408,1152,703,960,1820,61,1332,1832,1960,1828,704,1200],[]),
(0x25e0473143c401c7e0c383e67000000000,[0x190e2440cd0a400,0x198480b4042c4e0,0x31c71209a0404a0,0x190e0440a90c440,0x29824008ef44460,0x314871a0510b400,0x89053bc91038c0,0x46f23a2811e00,0x299023c46d22820,0x35073148310401],[567,12867,30,22,14,6,2,828,1080,1536,304,576,9,2060,1820,1940,33,1164,1060,1180,17,707,1300,1428,1928,1308],[]),
(0x42b050e4cc478007c33ba978000000000,[0x9808288911b8e0,0x18827200b1434c0,0x28c080bc51228c0,0x419658bcf023060,0x220433bc11340a0,0x1060338109244c0,0x31447b90b09da1,0x411833be302acc0,0x1010d3448709460,0x419652307089de0],[8771,8767,2,168,1280,164,1152,184,5,180,699,1680,576,17,1440,29,1180,1084,2072,1812,1420,1800,21,9,1792,824,1672,1560,1300,436,1664,1160,1424,13,1676,695,1856,960,33,700,2076,2080,1816,2064],[]),
(0x52305264f046301cc0f9b96c000000000,[0x20c07104b1438c0,0x31467120910bc00,0x2a1b13288f0ac00,0x308e51901044420,0x401e7284d112860,0x200a93382368a20,0x96023cc3741a1],[8771,8767,10,2,448,1280,164,184,180,699,5,1152,1800,13,1544,1688,1808,1440,2092,1664,1436,1928,1168,1084,1792,2056,17,576,1680,944,53,1300,21,1728,1428,1568,33,1944,29,832,1432,25,707],[]),
(0x52c050e4cc478007c339a778000000000,[0x1902803ced344a0,0x321c329c510b000,0x447190b1434c0,0x43cea2306589960,0x4c42b50e14460,0x31460438ef14420,0x102831cb114060,0x31447b90b09da1,0x40d848bcea2acc0,0x280c7144811b900],[8771,8767,2,192,1152,164,184,699,180,5,1084,1312,33,1664,9,1816,1436,1812,960,1160,1680,1792,1676,13,824,17,1424,564,1568,1932,21,1936,1560,25,1564,1724,2048,1556,1420,696,444,29,1300,707,1292],[]),
(0x4d404784a646c013c59a57c3000000000,[0x80c5138713b480,0x4c341caf14480,0x1950708090144c0,0x4186013c8b3c420,0x9c83280ce44440,0x215433a4ce8b040,0x31447b90b09da1,0x28c80140e90c500,0x3b90a2bc8188180],[8771,8767,2,192,1308,956,1172,696,180,699,5,1664,9,1440,1792,17,1084,184,1168,13,1688,2060,1416,1920,25,1672,552,1564,1304,1456,1432,1844,53,2048,1700,1164,21,2080,2068,812,33,1420,1288,1948],[]),
(0x4d4041e4a6460c1f059a57f0000000000,[0x3b8d1230af0a800,0x465138d13a480,0x198801142d444e0,0x1a0c1140eb044a0,0x21db12a86f33840,0x21c413390a2c400,0x31447b90b09da1,0x311053b4111bc40,0x194020b4f1240c0],[8771,8767,2,192,1152,164,184,699,176,5,1084,1440,9,1308,1536,1164,1688,1812,17,952,1792,29,1936,1288,25,808,1948,2048,1672,1432,33,308,1940,61,1676,21,1724,1416,1420,13,704,1296,1820,564,1304],[]),
(0x43505464f046301cc0fb955c000000000,[0x82720cd12b900,0x30d053849114000,0x41df1330901ac40,0x98a32010d144e0,0x219c51b4510bc00,0x9ca6040911a500,0x418e42bc111ac40,0x96023cc3741a1,0x5472244e8b4a0],[8771,8767,8763,1088,828,568,1440,1296,564,21,695,1688,25,17,440,29,1548,692,1428,1668,192,444,2076,5,1152,2060,33,1928,1796,9,1808,1,1568,13,1172,1664,1432,1936,1800,1280,1156,1804,56,1436,296,572,1564,52,2080,1544,1932,940,707,1084,1944],[]),
(0x46c05464f046301cc0fb275c000000000,[0x1a081118ef2c400,0x20867080ce444a0,0x5063b4512c080,0x38e064081123020,0x299248b4ea02c20,0x90a83404d044e0,0x2d813954f72461,0x89d482b0cb12460],[8771,8767,10,2,192,1288,444,1152,440,180,13,5,1792,1544,695,1808,1952,1688,2076,1172,57,1708,1568,1928,1432,828,33,1936,692,61,17,1800,1680,960,2048,1440,1180,29,25,699,1304,21,1664],[]),
(0x49505464f046301cc0fad55c000000000,[0x90c30150d144e0,0x20c27008b1438c0,0x40ce6140112b020,0x31067120b10bc00,0x315043b4510ac00,0x110063bcaa1c500,0x195c70a05024400,0x11220a8ad8b8e0,0x96023cc3741a1],[8771,8767,8763,1088,828,568,1440,1296,564,29,25,695,2072,1564,940,13,1,704,1172,572,21,820,1668,1664,17,1804,5,1800,1680,1432,1952,1808,9,1684,2104,1156,1792,1548,1544,180,1280,1796,1688,1932,448,1928,36,33,1568,304,832,2080,1436],[]),
(0x4c305464f046301cc0fa795c000000000,[0x10485180ce444e0,0x1a1d121a01101e0,0x315043b4510ac00,0x189043b8b10b000,0x1923033900105e0,0x40c2c040e511220,0x200c32b8f113420,0x96023cc3741a1,0x1da20c48a324a0,0x215c61b4510c000],[8771,8767,10,2,448,1280,164,184,180,699,5,1152,1800,13,29,1544,1440,1808,1084,1436,2092,1928,1680,1172,1792,1432,576,21,2056,33,17,2080,704,1180,1936,944,65,8759,1428,1568,1664,61,828],[]),
(0x53405584f0460c1f00f99753000000000,[0x40087304b11bc40,0x185a730051240a0,0x4e3438b123040,0x315043b40b1c440,0x105a8180d12b880,0x31d002c0511ac20,0x208c02b8f10b460,0x8a1243a86c2ac40,0x96023cc3741a1],[8771,8767,2,192,1312,1084,1180,944,184,695,1536,5,21,1972,1792,1440,1688,2060,29,1172,1920,420,9,1160,1936,33,680,1296,1944,2048,2100,568,17,1804,1432,828,13,296,440,8763,1428,1436,25,572,1164,1800],[]),
(0x45c04c6489c4b034c763479c000000000,[0x9503380d024440,0x102231c71434a0,0x41467140910b000,0x21c401b50f0c4c0,0x10cc42bc2e444e0,0x220030bcd112ce0,0x305c8280513a460,0x2d813954f72461,0x81078b4b032c80],[8771,8767,10,2,192,1288,444,1152,440,180,13,5,25,1800,1664,1544,1304,695,1820,1408,2080,1680,57,1556,948,53,1068,1440,1812,29,1948,704,2048,1844,1692,1296,1688,1084,1936,2108,1724,33,21],[0x6460f7356a4a0e62906208021e1e080]),
(0x47404d848e448c37071b1793000000000,[0x4e83148e14460,0x21d13920679420,0x298401b8913a420,0x1112850e2d32ca0,0x40c41240cb044e0,0x41ccf1448508c00,0x31447b90b09da1,0x31c40238712b420,0x4a833c71238e0,0x83c6e430f10ac00],[8771,8767,2,192,1340,420,184,699,176,5,1536,8759,21,1792,2060,13,1176,820,25,1820,1300,1680,1440,17,1920,1672,9,1088,29,53,556,1688,1172,1424,2048,1304,1692,1952,1288,952,1812,1420,1160,1948],[]),
(0x56806b049c441c3e06392ea7000000000,[0x8e4099111b8a0,0x880621d101c4a0,0x4198488c4a0a400,0x9ca60091123c60,0x19147496286acc0,0x31447b90b09da1,0x4118588c4b0a400],[8771,8767,6,2,320,316,699,312,304,9,1536,8759,33,1440,1304,21,1948,1168,1792,1428,820,2048,1820,1420,1920,2092,576,2076,1424,13,956,61,29,1844,1068,707],[]),
(0x5830698496444c3b0698f8b3000000000,[0x31c681143123400,0x10c872981144020,0x9d85721f122800,0x804e1bcc5244e0,0x204e62805143c60,0x9147619f1021c0,0x96023cc3741a1,0x398020b48e1c4a0],[8771,8767,10,2,448,1280,188,1160,184,436,13,5,33,1416,1536,699,1312,2072,1692,1552,1940,936,1176,2056,25,1820,1684,1688,29,692,1600,1672,2068,21,572,1208,1920,820,2108,707,1068,17,1796],[])]

set_option maxRecDepth 9999 in
private def da_17_10 : Ds := [
(0x59806b049c441c3e0638cea7000000000,[0x9c4330091438a0,0x184328491440e0,0x11c8f1962801820,0x822f31e08111c0,0x20e226a0a93acc0,0x60f11d8671620,0x8918540c4a0a400,0x96023cc3741a1],[8771,8767,14,6,2,320,1292,548,564,312,695,1536,9,17,1420,1792,2072,1692,1920,1184,1428,1816,2048,1308,1064,1468,952,53,65,21,820,25,1676,2100,692,8763,2084,707,956],[]),
(0x4d8057043c478007cc3a4f47000000000,[0x10c27200b1434c0,0x135110820470de0,0x399c3414510b000,0x45073148310401,0x96023cc3741a1,0x38d8089109328a0],[8771,8767,14,6,2,320,1292,548,564,312,695,17,9,1664,1164,1420,1792,1568,1676,1920,1564,2048,1840,1560,1084,936,1556,33,812,8759,65,676,61],[]),
(0x538057043c478007cc398f47000000000,[0x10c27200b1434c0,0x100e409870444a0,0x11c24400ce2c460,0x28d82890cb428e0,0x7c10d338510b000,0x96023cc3741a1],[8771,8767,14,6,2,320,1292,548,564,312,695,17,9,1664,1164,1420,1792,1568,1676,1920,1564,2048,1840,1560,1084,21,960,1556,65,8759,61,25,812,33],[]),
(0x558057043c478007cc394f47000000000,[0x10c27200b1434c0,0x400c4104af3c460,0x380442847034500,0x3118188cea2ad00,0x96023cc3741a1,0x399c3414510b000,0x89103b62470c00],[8771,8767,14,6,2,320,1292,548,564,312,695,17,9,1664,1164,1420,1792,1568,1676,1920,1564,2048,1840,1560,1084,960,65,21,8759,1556,61,25,812,33,29],[]),
(0x4d4055843c478007cc3a5753000000000,[0x40066284f124040,0x10c27200b1434c0,0x18254104f1c4e0,0x895433ac49230c0,0x310403bc6a0c500,0x414c13c05103060,0x3882602071238a0,0x96023cc3741a1],[8771,8767,2,192,1308,932,1172,688,184,695,5,1792,29,1564,1664,1824,9,180,1164,21,1084,1560,25,1936,448,1288,2080,1920,1676,2068,952,13,33,2048,1428,2060,1296,828,1568,1672,17,552,1304,1680,699,312,1952],[]),
(0x4d8057043c466019cc3a4f47000000000,[0x11c24400ce2c460,0x284c70086d44480,0x4472a0d01c480,0x411c538c510b000,0x40804098af3c460,0x96023cc3741a1],[8771,8767,14,6,2,320,1292,548,560,312,695,9,17,1792,1548,1664,1180,1420,1952,2068,1920,1204,1432,1820,2048,1824,936,1472,65,33,1564,820,1336,1688,684,61,8763,1684,1704,1084,8759],[0x6460f7356a4a0e6290620802201e007]),
(0x558057043c466019cc394f47000000000,[0x380442847034500,0x40804098af3c460,0x8803298f143480,0x11c24400ce2c460,0x96023cc3741a1,0x5d1115e76a200],[8771,8767,14,6,2,320,1292,548,560,312,695,9,17,1792,1548,33,1920,1180,1420,1568,1688,1172,1312,2048,960,1944,1664,1084,53,1428,1564,61,1600,1844,25,812,57,29,707,65],[0x6460f7356a4a0e6290620802221e007]),
(0x534055843c478007cc399753000000000,[0x485320713bc40,0x8a05010cd3c460,0x1c24408ce2c460,0x38c28300502c480,0x409e72140a34420,0x199a82143102c40,0x11ca01b8d142420,0x31d012c05103060,0x96023cc3741a1],[8771,8767,2,192,1312,1084,1180,952,180,699,5,1664,9,1792,21,1432,828,184,1172,13,1680,17,1420,680,1672,1920,2072,1568,1296,564,33,1936,1160,1944,2048,695,1820,25,420,308,1164,960,1800,1300,2076,29,1288],[0x6460f7356a4a0e6290620802261e003]),
(0x4d8057143c421c5e0c3a4f47000000000,[0x284071209034460,0x21925521671c5a0,0x305050086f3c480,0x414430b41034480,0x3c5c460c4a0a400,0x4062510070238e0,0x881179e06621c0,0x94d03a18400c40],[8771,8767,14,6,2,320,1292,548,556,304,699,9,17,1536,1420,1180,1696,1920,1172,2048,1304,2068,1580,704,1336,61,1308,2080,1084,1952,25,2084,944,33,828,2092,707,57,2100,12855],[]),
(0x8478050f423c2e051cdc30f78000000000,[0x415a3310510bc00,0x404e400871340a0,0x215d11998879d40,0x3202313cf12b480,0x394861a0510b800,0x89b101d6682120,0x4c88c06d3ac40,0x134eb424d10c000,0x191e929d4672180,0x215c1618ea1be20],[12867,18,14,680,1292,6,2,703,292,1152,300,688,9,21,1408,1548,1696,1828,1704,25,1432,12859,1564,932,1724,2080,808,1304,2096,1580,29,1080,33,1856,2100],[0x6460f7356a4a0e62906208021c1e100]),
(0x5d0076047845c023c8785e4f000000000,[0x8904180ce2c4e0,0x9464009103c4c0,0x11c0618491434a0,0x10cc70809143ca0,0x96023cc3741a1],[8771,8767,10,6,2,448,444,1312,440,699,436,13,1664,29,1180,1432,1792,1428,8883,2048,2092,1920,948,1060,1832,1436,552,53,17,707,812,8763],[0x6460f7356a4a0e6290620802241e00f]),
(0xe40f076047845c023c87be04f000000000,[0x180251190f244e0,0x39503310510c000,0x1862a101a7721e0,0x188af234d109c00,0x189c7519b10bc00,0x1040f1b1a6521c0,0x18507100b133880,0x94671df11b420,0x86d0adc5511e0,0x86a0a5e4721a0,0x21d805a0b08a4c0,0x41073148310401],[12863,18,10,6,2,707,424,1280,676,1168,688,684,13,21,1552,1424,1824,1692,1060,1944,1448,1192,1596,940,1468,1204,1576,816,1592,1216,703,1460,8875],[]),
(0x23070d0f423c2e051cdc2f078000000000,[0x20e0f3a180299c0,0x214500bce81c4c0,0x1954f391c280180,0x105464a167045a0,0x390c828c510c000,0x4c8124ab3b460,0x8ca0a62859da0,0x41ca22246e0c400,0x415a3310510bc00,0x28c813c4cc04040,0x134eb428d10a400],[12867,18,14,6,2,300,707,296,688,1548,29,1824,21,9,1308,932,1472,1060,1408,1200,25,37,2072,1456,1964,1280,1208,1972,703,1852],[]),
(0x447c44e46c456029c93b71d8000000000,[0x888d1b8e8044a0,0x1a1607959021cc0,0x19a113b0af22d00,0x10229095476a1c0,0x89a8499d1028a0,0x21c614180f144a0,0x41d8279470244c0,0x39428040511b480],[8771,12859,14,6,2,296,1280,556,1420,292,560,9,17,695,1548,1152,2060,1304,65,2080,1692,1984,1568,812,2104,21,1824,1072,1444,1572,2068,1560,1600,61,1340,1460,707,45,1592],[]),
(0x478c48e45c44e031ca3b0fb8000000000,[0x1010438470344a0,0x410e628c510bc00,0x88b0235063c400,0x215071ac4f0b000,0x10405344e943880,0x40987080ae1c080,0x11a0371c2d44400,0x8ce0c2274a1a0,0x41603390510bc00,0x45073148310401],[8771,12859,18,14,680,1292,6,2,292,684,703,1152,688,9,21,1420,2048,1548,1692,1824,1304,65,320,2080,1572,1444,2108,804,2076,29,33,1460,2096,1592],[0x4c1d17a98b699071040520c20c12087,0x4c1cf8b14b6a0c71040520c20c14107]),
(0x647c44e46c456029c93b7198000000000,[0x20cd13c04f2ad00,0x29c231400d44480,0x19d917956682080,0x1250d0a8a674400,0x411c628c500b000,0x21d857820b41860,0x5d1119a849540,0x1250a2b4d10b800,0x221608186c3bca0,0x21a111a16779580,0x3914530c4f0a000,0x1a1608188c3c5e0,0x20e2c3a16279600],[12867,14,6,2,296,1280,703,560,556,25,1548,1420,699,676,9,1340,17,2068,1304,804,12839,1692,1824,940,1072,1460,1592,37,704,1572,1600],[]),
(0x2487c48e45c44e031ca3af1b8000000000,[0x415c3310510c000,0x1182801cb123460,0x4148619c510bc00,0x1a126214500b000,0x99516a127101c0,0x21568799871c600,0x89a65213101dc0,0x191483942b13c00,0x2222628c500b000,0x214500ad07180c0,0x144ca09d25011a0,0x45073148310401],[12867,18,14,6,2,296,1280,703,688,292,1152,684,9,1548,21,1420,1824,12859,2072,1444,1308,1328,832,1436,1340,1072,1840,1460,956,2084,1336,707],[]),
(0x2907150f323c2e051c3c37138000000000,[0x291071c02f33800,0x88a9234e8044c0,0x1040341cb122cc0,0x506124ab3b460,0x29c603103044440,0x29df119208619c0,0x88115994869d20,0x2b8cc440713bc80,0x54b31da349040,0x39523310510c000],[12867,18,14,6,2,296,707,688,1548,29,1724,940,9,932,21,1952,1564,1216,1068,1456,25,1280,1960,1200,2072,12847,1464,944,703,1972],[]),
(0x828730f1323c2e041cc3b7138000000000,[0x20cce01e01408a0,0x214500b8d141c60,0x41c440047133ca0,0x3002312d09234a0,0x2c0f11ad06231c0,0x804d33e2851d20,0x238d128d875a200,0x3cd169d414a040,0xa50a3b44f044c0,0x1002a42627799a0],[12867,18,14,6,2,296,25,684,1420,703,1304,820,9,21,1852,804,816,1088,1180,2088,1572,1076,812,1328,37,29,1196,1708,1824,1464,33,2100,1200,1576,1280],[])]

set_option maxRecDepth 9999 in
private def da_18_0 : Ds := [
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0x6a9915a601781c0,0x20468100ea324a0,0x460f7358b52401,0x49073148310401,0x4a307b9ac5a921],[66,62,58,54,50,46,42,38,2,6,10,14,18,22,26,30,69,33,5319],[0x1283dcd62d4989cc520c4102000200201,0x1283dcd62d49898a41882041c00400203,0x1283dcd62d49894831040839800600207,0x1283dcd62d4989062081073140080020f,0x1183dcd62d49920e6290620800080021f,0x1183dcd62d49920e6290620800060023f,0x1183dcd62d49920e6290620800040027f,0x1183dcd62d49920e629062080002002ff,0x127b9ac5a93181cc520c4102000000601,0x127b9ac5a931818a41882041c00a00603,0x127b9ac5a931814831040839800c00607,0x127b9ac5a931810620810731400e0060f,0x127358b5263079cc520c4102001200e01,0x127358b52630798a41882041c01400e03,0x127358b52630794831040839801600e07,0x127358b52630790620810731401800e0f,0x126b16a4c60f71cc520c4102001a01e01,0x126b16a4c60f718a41882041c01c01e03,0x126b16a4c60f714831040839801e01e07,0x126b16a4c60f710620810731402001e0f,0x128c1ee6b16a49cc520c4102002203e01,0x128c1ee6b16a49cc520c4102002407e01,0x128c1ee6b16a49cc520c410200260fe01,0x128c1ee6b16a49cc520c410200281fe01]),
(0x1010000ff03fe0ff87fc7fcffbffff000000000,[0x314f120c520a000,0x88467100ca2a480,0x2450938c4609400,0x94443987244400],[327,58,54,50,46,42,38,1988,1088,26,22,18,14,10,6,2,2212,29,964,2080],[0x11941ee6b16a4a0e629062080000200ff,0x128c1cd62d497a0e6290620800102020f]),
(0x10180007f03fe0ff87fc7fcffbffff000000000,[0x202478a0a3104c0,0x314f120c520a000,0x10627180ca2a480,0x20d093c44609400],[8519,2,6,10,14,18,22,836,2080,2076,58,54,50,46,42,38,455,1984,25],[0x11941ee6b16a4a0e62906208000a2007f,0x128c1cd62d497a0e62906208002a2020f]),
(0x101c0003f03fe0ff87fc7fcffbffff000000000,[0x9488188123c4c0,0x290f130c520a000,0x5316d4c601701e0,0x20468100f1324a0,0x2222619c5209400],[8647,58,54,50,46,42,38,30,26,1088,2072,583,1988,18,14,10,6,2,21,708],[0x11941ee6b16a4a0e62906208000c2003f,0x128c1cd62d49798a441c6208002c2020f,0x128c1ac5a92f718a441c6208002e2060f,0x128c18b525ee698a441c6208003020e0f]),
(0x101e0001f03fe0ff87fc7fcffbffff000000000,[0x20cd12c80811c20,0x5b12f54600685c0,0x20468100f2344a0,0x18828048b1390c0,0x49073148310401],[8775,58,54,50,46,42,38,30,26,22,1088,2068,14,10,6,2,2176,1988,711,69,17,61,8899,580],[0x128c1cd62d497948341cc208003200227,0x128c1cd62d497a0e62882020c03400263,0x128c1cd62d497a0c520c4101c036002e1,0x11941ee6b16a4a0e62906208000e2001f,0x1193dcd62d4980c4101cc522001020201,0x1193dcd62d4980c41018a441c02a20203,0x1193dcd62d4980c41020e629002c20207,0x128c1cd62d4979cc52206208003a2020f,0x11941ac5a92f70c4101cc522003820601,0x128c1ac5a92f70c41018a441c03c20603,0x128c1ac5a92f70c41020e629003e20607,0x128c1ac5a92f71cc5220620800402060f,0x128c18b525ee69cc520c4102004220e01,0x128c18b525ee68c41018a441c04420e03,0x128c18b525ee68c41020e629004620e07,0x128c18b525ee69cc52206208004820e0f,0x128c1ee6b16a49cc520c4102004a21e01,0x128c1ee6b16a49cc520c4102004c23e01,0x128c1ee6b16a49cc520c4102004e27e01,0x128c1ee6b16a49cc520c410200502fe01]),
(0x1810000ff01fe0ff87fc7fcffbffff000000000,[0x314f120c520a000,0x88467100ca2a480,0x2450938c4609400,0x3c91130c4509000],[327,62,1084,2080,54,50,46,42,38,1860,26,22,18,14,10,6,2,2212,29,964],[0x11941ee6b16a4a0e629062080012200ff,0x128bdcd62d49820e6290620800382020f]),
(0x18180007f00fe0ff87fc7fcffbffff000000000,[0x1143200e27220c0,0x314f120c520a000,0x10627180ca2a480,0x20d093c44609400],[455,62,1084,2080,54,50,46,42,38,30,2076,1860,12615,2,6,10,14,18,22,836,25],[0x11941ee6b16a4a0e6290620800142007f,0x1193dcd62d49820e62906208003c2020f]),
(0x181c0003f007e0ff87fc7fcffbffff000000000,[0x214f23450118040,0x290f130c520a000,0x20468100f1324a0,0x8a9835a44e0b400,0x10026195123c480],[12743,2,6,10,14,18,30,26,1088,2072,62,54,50,46,42,38,583,1084,1860,65,708,21],[0x11941ee6b16a4a0e6290620800162003f,0x1193dcd62d49818a441c6208003e2020f,0x128c1ec5a92e698a441c620800522060f,0x128c1ee6b16a498a441c6208005420e0f]),
(0x181e0001f003e0ff87fc7fcffbffff000000000,[0x11026048a3444e0,0x41cc42c8101bc40,0x5a5f182986695c0,0x531215b40e8c040,0x20468100f2344a0,0x39830149e428d00,0x20cd12c80811c20,0x8a9835a44e0b400],[12871,30,26,22,1088,2068,14,10,6,2,62,54,50,46,42,38,711,1084,1860,65,33,2176,69,8899,17],[0x128bdcd62d498148341cc208005600227,0x128bdcd62d49820c520c4101c058002e1,0x128c1ec5a92e6948341cc208005a00627,0x128c1ec5a92e6a0c520c4101c05c006e1,0x128c1ed62d4971cc52206208005e0820f,0x128c1ed62d497148341cc208006008227,0x128c1ed62d49720e62882020c06408263,0x128c1ed62d49720c520c4101c066082e1,0x11941ee6b16a4a0e6290620800182001f,0x1193dcd62d4980c41020e629002e20207,0x1193dcd62d4980c41020e62900402020f,0x11939ac5a93078c41020e629005220607,0x128c1ec5a92e69cc52206208006e2060f,0x128c1ee6b16a48c41020e629007020e07,0x128c1ee6b16a49cc52206208007220e0f,0x128c1ee6b16a48c41020e629007421e07]),
(0x1400f810001fe0f807fc7fcffbffff000000000,[0x2a2033105109c00,0x188f0304b222000,0x414e3310520c400,0x188ce24a0809c00,0x298110c88338900,0x184c53811214080],[323,12871,960,26,22,18,1952,12483,50,46,42,38,10,6,2,711,13,57,2192,61,1852],[0x128c1ee62d496a0a419cc208006210217,0x128c1ee62d496a0e62906208006810233,0x128c1ee62d496a0e520c4101806a10271,0x128c1ee62d496a0e62906208006c102f0]),
(0x1c10000ff01fe07f87fc7fcffbffff000000000,[0x314f120c520a000,0x88467100ca2a480,0x2450938c4609400,0x94443987244400],[327,62,58,1080,2080,50,46,42,38,1732,26,22,18,14,10,6,2,2212,29,964,65],[0x11941ee6b16a4a0e62906208001a200ff,0x1193dcd62d4982062080e62900422020f]),
(0x1c180007f00fe03f87fc7fcffbffff000000000,[0x28c873083244400,0x31e3202081188a0,0x10627180ca2a480,0x20d093c44609400],[455,62,58,1080,2080,50,46,42,38,30,2076,1732,16711,22,18,14,10,6,2,836,25],[0x11941ee6b16a4a0e62906208001c2007f,0x1193dcd62d49820e6290620800442020f]),
(0x1c1c0003f007e01f87fc7fcffbffff000000000,[0x28cd23c50120040,0x290f130c520a000,0x20468100f1324a0,0x8846c1016551120,0x1467090d144840],[583,62,58,1080,2080,50,46,42,38,30,26,18,14,10,6,2,2072,708,16839,65,21,5303],[0x11941ee6b16a4a0e62906208001e2003f,0x1193dcd62d49818a441c620800462020f,0x1192d4973590798a441c620800702060f,0x128b9ac83d6a498a441c6208007c20e0f]),
(0x1c1e0001f003e00f87fc7fcffbffff000000000,[0x20a231c8f1b820,0x3a0a43481013c60,0x20468100f2344a0,0x399c3414500bc00,0x83d484b8ec32ca0,0x6a9915a44f0b800],[711,62,58,50,46,42,38,30,26,22,1080,2068,14,10,6,2,65,16967,69,580,8899,17,33],[0x128bdcd62d498148341cc208007600227,0x128bdcd62d49820c520c4101c078002e1,0x128b9ac5a9307948341cc208007a00627,0x128b9ac83d6a4948341cc208007e00e27,0x128b9b062d497a0c520c4101c080042e1,0x11941ee6b16a4a0e6290620800202001f,0x1193dcd62d4980c41020e629003020207,0x1193dcd62d4980c41020e62900482020f,0x1192d497359078c41020e629005420607,0x1192d497359078c41020e62900722060f,0x1192d4983dcd60c41020e629007c20e07,0x128b9ac83d6a49cc52206208008220e0f,0x128bdcd8316a48c41020e629008421e07,0x128bdcd8316a49cc52206208008621e0f]),
(0x1f0001ff03fe0ff87fc3fc7f9feff000000000,[0x94443987244400,0x88467100ce2b480,0x314f120c520a000,0x2450d38c4609400],[327,62,58,54,2116,1072,1068,1064,1568,1060,46,42,26,22,18,14,10,6,2,38,29,964],[0xd9460f7316a4a0e629062080022200ff,0x1193dcd8316a4a062080e629004a2200f]),
(0x1f8001ff03fe0ff87fc1fc3f8fe7f000000000,[0x1188028cf244420,0x1988129e2814800,0x20d0d3c44609400,0x10627180ce2b480,0x625505c9a77a1c0],[455,62,58,54,46,42,38,1060,1568,30,2,6,10,14,18,22,1564,836,25,5315],[]),
(0x1fc001ff03fe0ff87fc0fc1f87e3f000000000,[0x188d23c501200a0,0x290f130c520a000,0x20468100f1334a0,0x625505c9a77a1c0,0x88470101e5711a0,0x2040828cf234440],[583,62,58,54,46,42,38,1060,1568,30,26,18,14,10,6,2,1560,708,49,20935,5315],[0x11939b07b16a498a441c620800742600f,0x11941ee6b16a498a441c620800842e00f]),
(0x1fe001ff03fe0ff87fc07c0f83e1f000000000,[0x320033944a0a480,0x3a0cc2c92458d40,0x20468100f2344a0,0x6492552cd043ce0,0x5a9a8624ef338a0,0x188080a48e334e0],[711,62,58,54,46,42,38,1060,1568,30,26,22,14,10,6,2,49,1556,8883,69,33,2116],[0x11941ee6b16a48c41020e62900862e00f,0x128c1ee6b16a49cc5220620800883e00f]),
(0x3f0001ff03fe0ff83fc3fc7f9feff000000000,[0x31ca28a24118080,0x88467100cf2b880,0x310e11944804a20,0x2450e38c4609400],[327,62,58,2116,1076,1072,42,38,1060,1440,26,22,18,14,10,6,2,1696,50,29,964],[0xe9460f6b16a4a0e629062080024200ff,0x1193dd06b16a4a062080e629004c2400f])]

set_option maxRecDepth 9999 in
private def da_18_1 : Ds := [
(0x3f8001ff03fe0ff81fc1fc3f8fe7f000000000,[0x28c873083244400,0x4adaf549c782180,0x10627180cf2b880,0x31e3202081188a0],[455,62,58,50,46,42,38,1060,1696,30,22,18,14,10,6,2,1692,836,5315],[]),
(0x3fc001ff03fe0ff80fc0fc1f87e3f000000000,[0x20c120a227118a0,0x62d524b4cf438e0,0x4a9806acef34100,0x1488184513c8c0],[583,62,58,50,46,42,38,1060,1696,30,26,18,14,10,6,2,1688,708,53,25031],[]),
(0x7f0001ff03fe07f83fc3fc7f9feff000000000,[0x314f120c520a000,0x2450f38c4609400,0x88467100d02bc80,0x94443987244400],[327,62,2116,1080,1076,1824,1072,54,1068,50,1064,46,1060,42,38,2,6,10,14,18,22,26,57,964,29,28871],[0xf9460e6b16a4a0e629062080026200ff,0x1193e0e6b16a4a062080e629004e2800f]),
(0x7f8001ff03fe03f81fc1fc3f8fe7f000000000,[0x310a8188113c820,0x525a762e4f441c0,0x31213a90e5c5e1],[455,62,54,50,46,42,38,1060,1824,30,22,18,14,10,6,2,1820,836,5315],[]),
(0xff0001ff01fe07f83fc3fc7f9feff000000000,[0x198a13a22414800,0x2451038c4609400,0x94443987244400],[327,58,54,50,46,42,38,1060,1952,26,22,18,14,10,6,2,61,964,29,5315],[0x10945ee6b16a4a0e629062080028200ff,0x11941ee6b16a4a062080e62900503000f]),
(0xff8001ff00fe03f81fc1fc3f8fe7f000000000,[0x2183200c478a0a0,0x4b16d51e08749e0,0x31213a90e5c5e1],[455,58,54,50,46,42,38,1060,1952,30,22,18,14,10,6,2,1948,836],[]),
(0x1ff0000ff01fe07f83fc3fc7f9feff000000000,[0x31213a90e5c5e1,0x4a0f7358b52501,0x3805208cc42a220],[327,62,58,54,50,46,42,38,1060,2080,26,22,18,14,10,33,29,964,65,6,2],[]),
(0x1400f818000fe0f807fc7fcffbffff000000000,[0x2a20321c5109800,0x184f2440a4100c0,0x28cf0118920a000,0x18892301050c0e0,0x414e3310520c400,0x3a0822c8060c460],[451,12871,12611,832,22,18,1952,50,46,42,38,1948,10,6,2,2192,711,57,13,1852],[0x128c1ee62d49698a41a0e208008a10217,0x128c1ee62d4969cc82906208008c10233,0x128c1ee62d4969cc520c4102008e10271]),
(0x1400f8070031e0f807fc7fcffbffff000000000,[0x104b020ce644800,0x184b2240c710100,0x188b0220f209800,0x414e0218510c860,0x188ce2c08809c00,0x188050c8f0438c0,0x1010e3864419600,0x19a04014223c900],[12739,12871,30,1088,22,18,1936,10,6,2,50,46,42,38,579,440,1792,828,57,13,1732,8891,69,711,25,1988,61],[0x128c1ee62d496a0e520cc208009010287,0x128c1ee62d496a0e2080c520c09210383]),
(0x1600f8070031e0f807c07fcffbffff000000000,[0x1049028d06048e0,0x184b2240c710100,0x10ce408110334a0,0x214e0320710c840,0x10c080c8ee334a0,0x8ced4120511800,0x188a834081048e0,0x801a871c2912860,0x1010d3864419600,0x8d248090e3b400],[12739,711,54,46,42,38,30,1088,1944,18,10,6,2,1792,436,22,1936,579,828,57,13,69,1852,1988,16967,61],[0x128c1ed62d49720e520cc208009410287]),
(0x10e0f8070031e0ff87fc7fcf83e1f0000000000,[0x184d0208f201500,0x104f201a0419500,0x8004c1854859d20,0x106121812859d40,0x80c0a0c92712160,0x414e3310520c400],[12739,711,54,50,42,38,30,1088,1944,18,10,6,2,420,1408,22,1936,579,828,45,13,1860,2076,1956],[]),
(0x1800f610003e007f83fc7fcffbffff000000000,[0x2a2033105109c00,0x188f0304b222000,0x414e3310520c400,0x188cf24a0809c00,0x14f019a4122040,0x298110c88338900],[323,12871,1080,1600,46,42,38,1076,26,22,18,16579,10,6,2,2192,711,57,1824,54,61,960,13],[0x128c1ed62d49720a419cc208009610217,0x128c1ed62d49720e62906208009810233,0x128c1ed62d49720e520c4101809a10271,0x128c1ed62d49720e62906208009c102f0]),
(0x41078138018e07c07fc7fcffbffff000000000,[0x1948131c1214500,0x39803104b244080,0x31c251441024860,0x19511048c1208e0,0x5262e5c1e661da0,0x388901c8c809400,0x39603310520c400,0x1951111a41200e0,0x101101c8c539020,0x290c81c81111c20,0x9a4311c802c100,0x20c4f0c507918a0,0x88e4349002c060,0x49073148310401],[8775,8771,50,46,42,38,26,18,14,708,6,2,1792,320,1932,2200,2048,61,711,69,1824,2188,2072,21,964,65,2240,1724,53,29,9,707],[0x128c1ee62d496a0a438c4608009e0021b,0x128c1ee62d496a0e6188a40800a00024b,0x12845cf62d496a0e6204031140a000259,0x128c1ee62d496a0a4188e10180a2002c9,0x128c1ee62d496a0e61040520c0a400343,0x128c1ee62d496a0e6188a10100a600349,0x12845cf62d496a0e6290620800a400358,0x11849af62d4971c83104062a00a8003c1,0x11941ed62d4971c83315020800a8003c8,0xf9460e6b16a4a0e629062080060300c0,0x10945cd62d49798e81040520c06a30240,0x10945cd62d497a0e61040520c08e302c0,0x10945ee5a92d618e81040520c09a30640,0x128c1ee5a92d620e6290620800b4306c0,0x128c1ee6b16a4a0e6290620800b630e40,0x128c1ee6b16a4a0e6290620800b831e40,0x128c1ee6b16a4a0e6290620800ba33e40]),
(0x407881e0003e0c387fc7fcffbffff000000000,[0x88f2440d120060,0x88033a0b2244c0,0x8867244d244000,0x52e2e4c1e168180,0x10472244c0440e0,0x4d02c48891c40,0x100b13410408e40,0x208061c8e1440a0,0x4b11c8e611100,0x41a23394520bc00,0x188060c8e4440a0,0x11026048a3440e0,0x49073148310401,0x1220509c921c400],[8775,8771,50,46,42,38,30,22,14,6,2,324,1812,828,1948,2176,2060,9,1940,707,65,576,1804,2048,2204,1092,69,53,5303,33],[0x128c1ee62d49698a8390620800a800227,0x11941ed62d4970c45418870800a60022b,0x128c1ee62d4969cc520c480800aa00263,0x10945cd62d4979101018a71880a00028b,0x11941ed62d4971d031040521809e00299,0x108c9ae62d49798a4404071880a6002a3,0x128c1ee62d496a0e6290610080ac002a9,0x128c1ee62d496a0e6290620800ae002b8,0x128c1ee62d496a0e4198a20800b0002e8,0x11849af62d497040311d0521809e00389,0x128c1ee62d496a0e6290620800b200398,0x11849af62d49710672a0c20800ae003a8,0xf9460e6b16a4a0e62906208006430007,0x10945cd62d4978c410148732006830201,0x10945cd62d4978c410148839808c30203,0x10945cd62d49798a41a0e208009230207,0x10945ee5a92d60c410148732009830601,0x128c1ee5a92d61cc520c480800bc30603,0x128c1ee5a92d620e6290620800be30607,0x128c1ee6b16a49cc520c410200c030e01,0x128c1ee6b16a49cc520c410200c231e01,0x128c1ee6b16a49cc520c410200c433e01]),
(0x40f08170011e08787fc7fcffbffff000000000,[0x188f12490501820,0x40467100d22c480,0x188d12c1070c800,0x188d02c4f20a000,0x5a92f845c168180,0x38468100d22c080,0x10647180d12c080,0x18245104f034500,0x49073148310401],[8775,8771,50,46,42,38,22,18,828,1936,10,6,2,452,1808,2176,2048,1988,711,69,61,1952,13,65,1092,2076,1728,2104,53,707],[0x108c9ae62d49798a41a0e20800a400217,0x128c1ee62d496a0e520c410180c600271,0x11941ed62d49720a720c410180b0002b1,0x11849af62d497150720c410180b000331,0x108c9ae62d4979cc4194410200ae00391,0x128c1ee62d496a0e6290620800c8003b0,0xf9460e6b16a4a0e6290620800663000f,0x108c9ae62d4979cc2080a41a006230201,0x108c9ae62d497a0e20808331408a30203,0x108c9ae62d4979cc20810520c09030207,0x128c1ee62d496a0e6290620800d03020f,0x108c9cf5a92d61cc2080a41a009630601,0x128c1ee5a92d620e2080c520c0d230603,0x128c1ee5a92d620e520cc20800d430607,0x128c1ee5a92d620e6290620800d63060f,0x128c1ee6b16a4a0e520c410180d830e01,0x128c1ee6b16a4a0e520c410180da31e01,0x128c1ee6b16a4a0e520c410180dc33e01]),
(0x1400f80f0021e0f807fc7fcffbffff000000000,[0x39482448061c420,0x188b02490709800,0x29c511bd0130080,0x4040510cd2240e0,0x398a8248111bc40,0x31c4f1c412220a0,0x414e3310520c400,0x398310490328880,0x18090321c711420,0x1882704890338a0,0x398a32481113c20,0x49073148310401],[12871,12867,26,22,18,956,1936,10,6,2,50,46,42,38,440,1792,711,65,13,1732,1856,2208,57,1852,53,707,69,29,1988,1728],[0x128c1ee62d496a0a419cc20800ca00217,0x12845cf62d496a0c2080a419c0ca00271,0x128c1ee5a92d620a419cc20800cc00617,0x12845cf5a92d620c2080a419c0cc00671,0x128c1ee62d496a0a419cc20800ce04217,0x12845cf62d496a0c2080a419c0ce08271,0x108c9ae62d497a062080e62900d010307,0x10945cd62d497a0e6290620800d020370,0xf9460e6b16a4a0e62906208005e30100,0x10945cd62d497a062080e629006c30300,0x10945ee5a92d62062080e629009c30700,0x128c1ee6b16a4a0e6290620800de30f00,0x128c1ee6b16a4a0e6290620800e031f00,0x128c1ee6b16a4a0e6290620800e233f00]),
(0x16180800f03e003f81fc7fcffbffff000000000,[0x2a22321c5009800,0x308f22450518020,0x28cf1118920a000,0x31251414670c040,0x218f14143214000,0x1a23231c4509000,0x30462010a889e40],[455,12867,54,1076,30,16711,1820,46,42,38,22,18,10,6,2,2064,836,57,707,13,61],[0x11941ed62d497106629d020800d220217,0x11941ed62d4970408188e62900bc20233,0x11941ed62d4971cc2080a41a00b420271]),
(0x16070800f03e00c7863c7fcffbffff000000000,[0x1a0922c4c009c40,0x1049128d06048e0,0x188b1220f209800,0x4cf2c48819c40,0x3a0500c8832c4c0,0x31ca1220521c000,0x184cf2c64801c40,0x50f38e4589840],[583,12867,54,820,22,18,1808,16839,46,42,38,30,10,6,2,444,1920,61,1604,65,1856,13,707,57,1972,1092],[0x11941ed62d49718e20810520c0d420287,0x11941ed62d4971062081073140be20383])]

set_option maxRecDepth 9999 in
private def da_18_2 : Ds := [
(0x1600f80f0021e0f807c07fcffbffff000000000,[0x31c834480514420,0x188b02490709800,0x88f03350419400,0x2a03104883388c0,0x188270488e334a0,0x839434b44c0ac00,0x18827048b033900,0x414e3310520c400,0x40c27008b034880,0x100241bccd2b8e0,0x398a32481113c20],[12867,26,22,18,956,1936,10,6,2,54,436,46,42,38,711,1792,57,1972,1852,69,29,65,1088,61,2208,13,707,1988],[0x128c1ed62d49720a419cc20800e400217,0x128c1ed62d49720e520c410180e600271,0x128c1ee6b16a4a0e520c410180e800671,0x128c1ee6ad49620a419cc20800ea02217,0x128c1ed62d49720e520c410180ec08271,0x128c1ed62d4972062080e62900ee10307,0x10945cd62d497a0e6290620800d620370]),
(0x10f0080f0021e0ff87fc7fc7f9feff000000000,[0x188b02450709800,0x19452018e40a220,0x104902c80619d00,0x3982f14a23220a0,0x40467100d22c080,0x11860394928a020],[327,12867,1068,1860,54,50,1064,1060,26,22,18,10,2,6,2048,1440,29,42,707,61,38,452],[0x11941ed6396a4a0e6290620800de2100f,0x11941ed6396a498a41a0e20800b621017,0x11941ed6396a4a0e6290201880c021033,0x11941ed6396a4990520c4101c0d821071]),
(0x10f80800f03e00ff87fc7fc3f8fe7f000000000,[0x2a22321c5009800,0x1a2272882604880,0x11e32020c419420,0x5a54c941e871da0,0x214f14187214000,0x30c522802722220,0x8cf2ca270a060,0x320100c88228ce0],[455,12867,54,50,42,38,1060,30,1436,20807,22,18,10,6,2,2064,45,836],[]),
(0x10e70800f03e00ff87fc7fcc7b1f8f000000000,[0x184b2244c710100,0x41cb120c5209800,0x188c72c4920a000,0x52d2c941e5719a0,0x184b130904048e0,0x408e6184b224400,0x80cf2c64712060,0x188b1220f209800,0x31213a90e5c5e1,0x52e4f82586711a0],[583,12867,54,50,42,38,804,1432,30,18,22,10,6,2,444,1920,1424,2076,1956,45,1092,1856,2224,65,1472],[]),
(0x10e0f80f0021e0ff87fc7fcf83e1f0000000000,[0x40cb02480711820,0x10c090ca0751960,0x10d05080d0248e0,0x41c5119240284c0,0x5aa036244e0b400,0x5a6405406d0b840,0x46b13e0551120,0x10c2a049275a200,0x414e3310520c400],[12867,26,22,18,956,1936,10,6,2,54,50,42,38,420,711,1408,45,1956,2080,13,1856,1088,8879,69,1988],[]),
(0x11f0080f0021e0ff87fc3fc7f9feff000000000,[0x188b02450709800,0x10ca73049144800,0x188070ca282c0c0,0x40467100d22c080,0xa0f03024411460,0x3146f44640204e0],[327,12867,1072,1860,54,1068,38,1060,42,46,26,22,18,10,6,2,1568,29,2048,707,61,452],[0x11941ed7316a4a0e6290620800e02200f,0x11941ed7316a498a41a0e20800b822017,0x11941ed7316a4a0e6290201880c222033,0x11941ed7316a4990520c4101c0da22071]),
(0x11f80800f03e00ff87fc1fc3f8fe7f000000000,[0x2a22321c5009800,0x31468104913c800,0x19e2012092098a0,0x5312d941e871d60,0x214f14187214000,0x320812c80714060,0x1008f2ca270a060,0x3943004883408c0],[455,12867,54,46,42,38,1060,1568,22,18,10,6,2,1564,836,13,2064],[]),
(0x11e70800f03e00ff87fc63cc7b1f8f000000000,[0x1a0922c4c009c40,0x8313252ccd238a0,0x2140b0c14831d20,0x53172824cd2b880,0x316498116752180,0x8d0f3ca2501840,0x4040410cd12c8e0],[583,12867,54,46,42,38,804,1560,30,18,22,10,6,2,444,1920,1552,1956,49,2076,1092,65,25031],[]),
(0x13f0080f0021e0ff83fc3fc7f9feff000000000,[0x188b02450709800,0x29d043445208c00,0x9892288e044460,0x1a229206538480,0x40467100d22c080,0x39871408850c800,0x398b120c520a000],[327,12867,1076,1860,1072,42,38,1060,1440,46,50,26,22,18,29,10,6,2,53,1696,707,452,61,2052],[0x11941ee6b16a4a0e6290620800e22400f,0x11941ee6b16a498a41a0e20800ba24017,0x11941ee6b16a4a0e6290201880c424033,0x11941ee6b16a4990520c4101c0dc24071]),
(0x13f80800f03e00ff81fc1fc3f8fe7f000000000,[0x2a22321c5009800,0x2881220c2889cc0,0x188f1304b222000,0x29e32220c010460,0x6352852e4f838e0],[455,12867,50,46,42,38,1060,1696,22,18,10,6,2,13,836,1692,707],[]),
(0x17f0080f0021e07f83fc3fc7f9feff000000000,[0x188b02450709800,0x300a23851224460,0x1d05244c20c860,0x40467100d22c080],[327,12867,1080,1824,1076,46,42,38,1060,1568,33,17,54,50,29,26,956,707,452,22,68,2048,10],[]),
(0x17f80800f03e003f81fc1fc3f8fe7f000000000,[0x2a22321c5009800,0x110b2004c819e20,0x214f14187214000],[455,12867,54,50,46,42,38,1060,1824,33,13,30,10,444,6,2,2072,2064,707,580,836],[]),
(0x1300fc070031e0c787c07c0ffbffff000000000,[0x184b2240c710100,0x104e41810c2c0c0,0x188240490c334a0,0x29c711124030500,0x2a08031c521c420,0x50d3c84519a00,0x9a861e090a860,0x1d05188d224020],[579,58,824,1944,50,42,38,30,22,18,1936,10,6,2,432,1472,16835,1664,53,711,61,69,1088,1988,1720,33],[0x128c1cd62d497a0e520cc20800f010287]),
(0x8107613801f0063831c7fcffbffff000000000,[0x39603310520c400,0x28e464444e3b480,0x4a9b0745e458d80,0x1cb021a4312020,0x30c1141da228480,0x2224628c4e0b400,0x1a221910ce2b4e0,0x31c251441024860,0x20c4d0c507918a0,0x291071c80e13420,0x104ef3220490c00,0x41462248ce03420,0x1011029a4339020,0x414871c80e13420,0x414672480e134c0],[8775,12867,54,46,42,38,26,18,14,692,1804,6,2,316,1920,2200,21,57,707,69,1824,1952,2072,964,2192,1972,65,8891,1984,29,711,9],[0x128c1ed62d49720a4188e10180f2002c9,0x128c1ed62d49720e61040520c0f400343,0x128c1ed62d49720e6290620800f600358,0x128c1ed62d49720c51040419c0f8003c1,0x11849ed62d4971d061040520c0cc20278,0xe941af8b16a49cc8290620800ce22078]),
(0x10e0fc070031e0c787fc7fcf83e1f0000000000,[0x9604198e204900,0x104e4181092c0c0,0x102491856851a00,0x188b0220f209800,0x408e6184b224000,0x8004c1854859d20,0x1880b0ca0449940,0x414e3310520c400,0x3a03201a0519040],[579,58,824,1944,50,42,38,30,22,18,1936,10,6,2,420,8879,16835,45,1088,1408,13,61,711,1988],[]),
(0x80f06170021e047823c7fcffbffff000000000,[0x188d12c1070c800,0x315032480e13420,0x525b073e2461560,0x20640b4e22c4c0,0x40467100d22c480,0x418a72480e1b440,0x188d02c4f20a000,0x532204ac2d83840,0x188b12490709800,0x1046704891440c0,0x10c060c8f1240a0,0x320822c80d1b820],[8775,12867,54,46,42,38,22,18,820,1808,10,6,2,452,1936,2176,25,57,1948,2228,69,707,1824,1092,65,61,13,711,33],[0x11941cd62d49794c41a0e20800f600217,0x128c1ed62d49720e520c410180fa00271,0x128c1ed62d49720e620c410140fc00331,0x128c1ed62d49720e6290620800fe003b0,0x108c9cd62d4979cc20810520c0cc20307,0x10945ee6b16a4a0e6290620800803000f,0x10945cd62d49798e20810520c09430207,0x10945cd62d4979d06290620800ee3020f,0x10945ec5a92e698e20810520c0f030607,0x128c1ee6b16a4a0e6290620801083060f,0x128c1ed6396a4a0e520cc208010a30e07,0x128c1ed6396a4a0e62906208010c30e0f]),
(0x3107c138018e06383e03e0ffbffff000000000,[0x2023138cd230a0,0x88054486c234e0,0x411861944f0b800,0x1903111a402a0e0,0x7b9454a22d23060,0x6b1424a20f0b800,0x122470808c2b460,0x8245820ed33040,0x28e418a0ee33c80,0x41462248cf03820,0x2a2221c8ce23ce0,0x10246440ac3b420,0x2224628c4f0b800,0x4482e13cad1b080,0x408060c88c3b4a0],[12871,12867,26,18,14,700,1932,6,2,50,304,42,38,58,1664,711,53,2200,61,1720,9,65,1952,69,1696,1968,21,1988,1728,707,29],[0x128c1cd62d497a0a4188e1018100002c9,0x128c1cd62d497a0e61040520c10200343,0x128458b735497a0e62906208010200358,0x128c1cd62dea4a0a4188e1018104006c9,0x128c18b7b9496a0e61040520c10601343,0x12845ee62d496a0e62906208010604358,0x10945cd5258b799071040520c0e810247,0x10945ac73d6a499071040520c0ec11047,0x108c9497358b79907290620800e820278,0x108c9cf6b16a49907290620800ec24078]),
(0x30f0c170011e047843c43cffbffff000000000,[0x188d12c1070c800,0x215e371e4d33100,0x314e82384d0b000,0x320822c80e1bc20,0x7b9916c92659540,0x18245104f034500,0x7b9b16216551120,0x635e7748aa32c80,0x38468100d22c080,0x73da8624ca22ca0,0x6b1464c88b741e0,0x40467100d22c480,0x635d07a64651560],[12871,12867,22,18,828,1936,10,6,2,50,816,58,42,38,707,1680,2232,1952,1080,25,61,1692,452,53,2096,2048,29,69,33],[0x128c1cd62dea4a0e520c4101810e00671,0x128c18b7b9496a0e520c4101811001271,0x12845ee62d4969d0520c4101811004271,0x128c1ee6b16a4a0e520c4101811205071,0x128c1cd62dea4a0e6290620801143060f,0x128c1ee6b16a4a0e62906208011630e0f])]

set_option maxRecDepth 9999 in
private def da_18_3 : Ds := [
(0x600fc0f0021e08007c07fcffbffff000000000,[0x38440198a874880,0x4a9d16c1e160160,0x188270488d340a0,0x40467100d22c080,0x414e3310520c400,0x100e8198ae24820,0x62df0745a551120,0x18826048903b500],[315,12871,2116,952,26,22,18,46,42,38,1592,10,6,2,12475,440,2048,8895,13,2192,29,1604,1972,2080,711],[0x128c1ee6ad49620a419cc208011804217,0x12845ae7ad49620c2080a419c11804271]),
(0x6107c138018e06003e07fcffbffff000000000,[0x28483119c704900,0x219c728c4f0a000,0x2900f0c9c718900,0x104ce3b4b244000,0x214ce3bc511c900,0x89c744860234a0,0x40092188a7099c0,0x19a77410a0a440,0x88b041a4e00ce0,0x39073148310401,0x291c74480313c20,0x29062348070c500,0x191077440f324a0,0x81c74406d32440],[443,12871,312,6,2,46,42,38,26,18,14,696,707,12603,2048,9,1988,2200,2188,1728,1592,964,53,33],[0x128c1ee6ad49620a438c4608011a0421b,0x11941ee62d4969d062906208011804247,0x128c1ee6ad49620e6188a408011c0424b,0x12845ae7ad49620e62040311411c04259,0x118498e7ad4969d061040520c11804278,0x11941ee62d4969c861890101411e04349]),
(0x6078c1e0003e003861c7fcffbffff000000000,[0x305c0408e42c860,0x11e050a0921c400,0x21c320384641460,0x1902e135102c8c0,0x41a23394520bc00,0x71da81bc8a2a4c0,0x20cc02c0f20b440,0x41c030c9c2244c0,0x100d129e4341020,0x214ed41a42181c0,0x88e504868244c0,0x2a1a171c8f32460,0x104e444860344a0,0x80712c8e411900,0x28de17110d3a4c0],[12731,12871,568,14,707,46,42,38,30,1080,22,6,2,571,2060,1988,2204,828,17,1728,2052,564,1604,33,9,1820,53,1804,57,25,1592,1940],[0x128c1ee6ad4960c48398a408011e0422b,0x128c1ee6ad4961cc520c4808012004263,0x10945ae62d4979101018a718811c0428b,0x11941ee62d4969d031040521811a04299,0x10945ae62d49799053840418811e042a3,0x128c1ee6ad49620e629061008122042a9,0x128c1ee6ad49620e4198a2080124042e8,0x118498e7ad496840311d0521811a04389,0x128c1ee6ad49620e62906208012604398]),
(0x60f0c170011e007843c7fcffbffff000000000,[0x188d12c1070c800,0x188d02c4f20a000,0x414e3310520b800,0x18245104f034500,0x40467100d22c480,0x10c060c8f1240a0,0x315072344f0b800,0x7350c23d4659520,0x315c32480f3b500,0x38468100d22c080,0x398a32480e13420,0x320822c80e1bc20,0x299e021c2e43440,0xcb13224409c40,0x31501248ee13c60,0x219217150f3b400],[12871,12867,22,18,828,1936,10,6,2,46,42,38,820,699,1680,25,2076,1952,1080,57,707,1988,948,53,2100,1604,2048,61,952,29,69,65,13,960,12859,33,1592],[0x128c1ee6ad49620e4198a208012800217,0x128c1ee6ad49620e520c4101812a00271,0x108c9ae7a92c598a41a0e208010600617,0x10945ee6a92c59cc520c4102011000671,0x11941ee62d496a0c520c4101c11202271,0x128c1ee6ad49620e520c4101812c04271,0x10945ae62d49798e20810520c11804287,0x11941ee62d496a0a720c41018124042b1,0x108c98e6ad4979cc20810520c11804307,0x118498e7ad496950720c4101812404331,0x128c1ee6ad49620e629062080130043b0,0x118498e7ad496990520c4101c11208271,0x128c1ee6b16a4a0e520c410181380a071,0x10945cd62d49798e20810520c0ea10287,0x108c98d72d4979cc20810520c0ea20307]),
(0x9087a047820007f86e05e0ffbffff000000000,[0x221e728c5109800,0x28c4f090f232000,0x410e628c520c000,0x104087c88d3b0c0,0x221e628c5009c00,0x105e80486c234a0,0x20e483880f31420,0x410c728c520c400,0x2924640c510c000,0x2a0871c810144c0,0x89e80486d2b0c0,0x824613d0d3b0a0],[319,12871,700,18,14,1824,42,38,704,6,2,2188,711,16575,2060,1664,21,65,57,2228,9,1080,1468],[0x128c1ee6b1495a0e620ca208012e0820f,0x128c1ee6b1495a0e6188a40801320824b,0x128c1ee6b1495a0e62906208013408278,0x12845ee635495a0c7188a40801320828b,0x12845ee635495a0c729062080134082b8,0x128c1ee6b1495a0e61040520c136082c3]),
(0x9033a00f820007f87c0730ffbffff000000000,[0x1bd0511c9109800,0x284e4321e304840,0x2bd0321c5009800,0x3a0a62441214060,0x80451b0f27b480,0x31c451c03244480,0x214080c0723b0c0,0x791a51306a0a400,0x10d0f3b4920c400,0x19e40118b122020,0x1490f19ca624420,0x41cc5148830c400,0x31c701488028500,0x795a60106c12420,0x30cb124840404e0,0x78d86008ad22420],[319,12871,956,26,1824,42,38,18,10,2,704,2200,711,2072,16575,5,2064,1080,964,2184,21,1468],[0x10945ee62d496a062298e408013208217,0x128c1ee6b1495a0e62906208013a0823c,0x128c1ee6b1495a0e62906208014008255,0x11849ee5b549620e52186208013c0825c,0x11941ee6ad49620e51888608013c08274,0x128c1ee6b1495a0e629062080144082c3,0x11849ee5b54962062080e5218142082c5,0x11941ee6ad496206239420218142082d1,0x11849ee5b54962062218e508013e082d4]),
(0x9078a047820007f86e061cffbffff000000000,[0x388911bd0609400,0x88a3021e4348e0,0x3a0450c0d224460,0x38c283140f14880,0x221e628c5009c00,0x21d802a1f01c8c0,0x1da87c4ca0a440,0xa0b131e4410c00,0x3d073148310401,0x214301310f19a40,0x190ec0c9e8308a0,0x29e4f40c440c0c0,0x791a530c4c0a400,0x5e8344a9134e0],[319,12871,956,1824,42,38,18,14,704,6,2,2176,711,1664,2076,16575,1468,1080,21,2204,25],[0x128c1ee6b1495a0e628c4408013c0821b,0x11941ee6ad49620e62906208013408287,0x128c1ee6b1495a0e6188a408013e0828b,0x12845ee635495a0e62040311413e08299,0x11849ee5b549620e61040520c134082b8,0x128c1ee6b1495a0e6188a1010142082c9]),
(0x90f0a00f820007f87c043cffbffff000000000,[0x984f40c1229c80,0x3d073148310401,0x3a1f230c4509000,0x180d2384457a080,0x31c822c80c44060,0x414e3310520c000,0x40467100d22c480],[319,12871,2116,1080,1468,42,38,1088,26,22,18,10,6,2,1664,960,1956,711,2176,13,53,1860,49],[0x10945ee62d496a0a4198e208013408217,0x108c9ee5b1496a0e2080a419813408271]),
(0x1300fc0f0021e08787c07c0ffbffff000000000,[0x2a03104883388c0,0x29d832184f0b800,0x188270488d330a0,0x414e3310520c400,0x18828048ad3c0c0,0x31c12144642b900,0x398a32480f13820,0xa006188f02c880,0x315e8702293a880,0x5259169162785c0,0x310e92822870de0,0x809010d2661da0],[711,58,50,42,38,26,22,18,952,16963,1936,10,6,2,1664,432,1968,53,61,1720,29,2208,69,1088,1092,707,65,13,16967],[0x128c1cd62d497a0a419cc208014600217,0x128458b735497a0c2080a419c14600271,0x128c18b7b9496a0a419cc208014801217,0x12845ee62d496a0c2080a419c14804271,0x11849497358b79c620810629010810307,0x108c94962dee6a062080e629011410707,0x11941cd5258b79d062906208010820370,0x109458b525ee6a0e62906208011420770]),
(0x10e70c00f03e00f807fc7fcc7b1f8f000000000,[0x184b2244c710100,0x188c72c4920a000,0x188b12051239800,0x414e3310520c000,0xc2411cb1438c0,0x188050c90e33c80,0x80cf2c64712060,0x1d0610cb224420,0x101e871c2d8b060],[583,58,8895,50,42,38,804,22,18,1424,30,10,6,2,440,2076,1920,61,1956,1092,45,20935,13,1472,65,707],[0x11941ac73d6a498e20810520c10a21087]),
(0x10e0fc0f0021e08787fc7fcf83e1f0000000000,[0x106491820659d40,0x82720ca9428c0,0x29c511a24030480,0x88699016851e00,0x414e3310520c400,0x314e12484e1bc00,0x525836ac2e13e00,0x31c12144642b900,0x5a6405406c0b440,0x105685120903060],[711,58,50,42,38,26,22,18,952,16963,1936,10,6,2,1408,420,1956,45,61,1464,1088,29,69,707,13,1988,65],[0x128c1ac7b96a4a0a419cc208014a01017,0x128c1ac7b96a4a062080e629014c11107,0x11941ac73d6a49d062906208010c21170,0x11941ee6b16a49d062906208011623170]),
(0x11e70600f03fe0f807c063cc7b1f8f000000000,[0x19a2411412404e0,0x408b2244c038460,0x506188913c8a0,0x1889132025048e0,0x398812a0521c000,0x4ad8454a0d338a0,0x10ce40810d344a0],[583,54,8891,46,42,38,804,1560,30,18,22,10,6,2,436,1552,2076,1792,57,1092,13,1600],[]),
(0x11e0f60f003fe087843c7c0f83e1f0000000000,[0x525835904e0b400,0x106501818659d40,0x414e3310520c400,0xc1485824c1a440,0x525807ac2d13a00,0x5a54164a0e1b400,0x2a1b220e22304e0],[711,54,46,42,38,420,1548,26,22,18,948,10,6,2,1828,1536,49,1588,1808,57,16963,29,1088,2208,13,1988],[]),
(0x8107713801f0063831c31cffbffff000000000,[0x215111c98271da0,0x28c0e445a721980,0x20ca9445c769980,0x216321a18669dc0,0x88e4349002c060,0x1c9029a430a040,0x2c5121918669dc0,0x104ef3220490c00,0x410c728c4d0b000],[8775,54,50,8891,42,38,26,964,18,14,688,6,2,1920,2188,2072,21,1804,1852,57,711,1952,69,1968,2224,2240,320,33,707,29],[0xf945cd6416a498e81040520c0ec21078]),
(0x80f07170021e047823c23cffbffff000000000,[0x188d12c1070c800,0x2a2403102e13060,0x40d8708091288c0,0x6b0ab245ee52120,0x40467100d22c480,0x2990f249a371d80,0x7353263e2451560,0x2924e321e260da0,0x749a663d0b228a0,0x188b12490709800,0x6348a2c5e04a1c0],[8775,54,50,1860,956,42,38,22,18,1936,816,10,6,2,2176,2076,25,57,1808,69,2224,707,448,1984,65,13,33],[0x10945cb525ed61d062906208014c3060f,0x128c1ee6b16a4a0e62906208014e30e0f]),
(0x31070f3803fe0ff83e03e06398ec7000000000,[0x20440a4ec2b460,0x290724452759940,0x291111996250520,0x2224628c4b0a800,0x5a511538ad1b080,0x3840330890448a0,0x21831024e82b060],[12871,26,18,14,6,2,308,1664,58,50,42,38,676,707,1420,45,33,304,1476,21,960,9,29],[0x128c1cd62d497a0e62906208015020278])]

set_option maxRecDepth 9999 in
private def da_18_4 : Ds := [
(0x10e0f707003fe0c7863c63cf83e1f0000000000,[0x9604198e204900,0x188c92c08809c00,0x102121854849d60,0x104e4181092c0c0,0x4461b0eb2a480,0x10c2904a0652160,0x8006f1056851d20,0x219023c8050c460,0x218a041c7114820],[579,54,50,816,1816,42,38,30,22,18,10,6,2,420,1808,8879,45,1408,13,711,1088,1988],[]),
(0xf07713803fe063831c31c7c1f0f8000000000,[0x4248a1ac4d0b000,0xc1121012751960,0x24512195a7619c0,0x6340f4394359120,0x100e434910184a0,0x190a0448ee0b040,0x5a9209220d13820,0x5250c5be41681c0],[711,54,50,42,38,26,18,14,688,16963,1804,6,2,1408,292,33,45,1472,1860],[]),
(0xc0f0b170001e087823c23cffbffff000000000,[0x188d12c1070c800,0x291a361e4f33900,0x23d876b90a324a0,0x314e82304f0b800,0x6b1f17492659540,0x18245104f034500,0x40467100d22c480,0x635f243889328a0,0x635c87a4ca22ca0,0x7b9a76488b328a0,0x7b5c84b0cb2a880,0x73da7624ca2ac80],[12871,12863,956,22,18,10,6,2,50,1732,816,42,38,707,1680,2076,25,53,1696,2224,1084,1808,952,61,33,2104,1476,29,69],[0x128c1ee6b16a4a0e520c4101815205071]),
(0x10e0f70f003fe087843c43cf83e1f0000000000,[0x10c060c8b03ad00,0x20066088a9428e0,0x414e3310520c400,0x31c8d2ca23609c0,0x1024908d6851e00,0x398120c46c29100,0x29251399c868d80,0x10505180d23c080],[711,54,50,42,38,1456,420,10,6,2,1408,26,22,18,944,1828,57,1808,45,21059,13,29,1088,2208,69,1092,707,65],[0x11849eb525cd61c620810629014e18107,0x11941ee6b16a49d062906208014e28170]),
(0x11e70e00f03e00f807c063cc7b1f8f000000000,[0x188cd2c48809c00,0x1049128d06048e0,0x8d31009c4799a0,0xc64e181e76a040,0x814c99116861d40],[583,58,54,8895,46,42,38,804,1560,436,10,6,2,30,18,22,13,25,33,707,1600,1552,61,1092,1924],[]),
(0x11e0fe0f0021e087843c7c0f83e1f0000000000,[0x525835904e0b400,0x31c032904d0b900,0xc1485824c1a440,0x414e3310520c400,0x629634ca0d0b840,0x8da7008aa33080],[711,58,54,46,42,38,1588,420,10,6,2,1536,13,948,26,22,18,21059,49,61,29,1936,1968,1088,1988,2208],[]),
(0x9107a08780c00cf85e03e0ffbffff000000000,[0x419e01945039020,0x104c323ca03c900,0x881238ca833c80,0x10cb233c81400e0,0x11c24419e51c800,0x29831140f222060,0x410c728c520c000,0x298871c81014420,0x390c828c520c400,0x2924130cf044440,0x2924730c510c000,0x780480a48d3b060],[447,12871,12867,42,38,22,824,16703,1812,14,6,2,304,1536,2060,572,2188,711,9,53,49,1732,33,1468],[0x128c1ee6b1495a0e4198a20801540820f,0x128c1ee6b1495a0e3118a40801560828b,0x12845ee6354959d03118a40801560830b,0x128c1ee6b1495a0e520c4608015808383]),
(0x9033a00f818009f87c0730ffbffff000000000,[0x40cc13bc02244a0,0x9de62904344800,0x188ef334920c400,0x31ca82443214060,0x8107194d213c80,0x314501c880404e0,0x3d073148310401,0x791a51306a0a400,0x9df241804188a0,0x15a67906c12420,0x30c1108a44414e0,0xd86788ad22420,0x3147009242400e0],[447,12871,42,38,26,952,16703,1816,18,10,2,704,2064,2184,1468,1672,65,436,711,1536,1084,1092,5,1552,33],[0x10945ee62d496986229d0408015608217,0x128c1ee6b1495a0e62906208015a0823c,0x128c1ee6b1495a020398a418815c08315,0x128c1ee6b1495a0a43986208015e0831c,0x12845ee635495a0a4188e608015e08334]),
(0x9138a107818009f83e031cffbffff000000000,[0x886d24507019e0,0x2841233ce820c40,0x19de82185009400,0x39623310520c000,0x4a6120921bce0,0x221e611cb208c00,0x88ef334b144800,0x3d073148310401],[447,12871,42,38,26,952,16703,1816,18,14,6,2,2176,49,1468,2060,711,33],[0x10945ee62d49698a440c4708015e0821b]),
(0x9087a04780700e386e05e0ffbffff000000000,[0x80a723c6234900,0x88af1a0043c8c0,0x1207223ca730020,0x88af200e3448c0,0x215061c830144e0,0x5053887223cc0,0x410c728c520c400,0x214510c0c71c900,0x410e628c520c000,0x2d3040041891e1,0x19430144f221900,0x1852415e339020,0x9237850d3b0c0],[575,12871,42,38,18,14,696,1804,6,2,304,1536,308,16831,1664,2080,1468,9,708,2208,49,69,53,1084,2200,707,61,1952,1596,65,29],[0x128c1ee6b1495a0e61040520c160082c3,0x128c1ee6b1495a0e62906208016208307,0x128c1ee6b1495a0e61040520c16408343,0x12845ee635495a0c71040520c16408383]),
(0x9198a078800e0fc061c19cffbffff000000000,[0x314612450d03c40,0x305e0408e42c860,0x1983203c47220a0,0x41c4f0b0d01c880,0x104c8014f224460,0x31503390520bc00,0x310f228c4f0a000,0x20cc82b02f3b400,0x3920540c520b000,0x410d228c4f09c00,0x88f11c8a4020c0,0x1a1a079ccc2a480,0x199807950d3a480],[575,12871,16831,42,38,30,22,14,6,2,312,1792,1088,2196,49,1676,53,1684,2076,1072,1468,1564,69,711,33,1732,17,1724],[0x10945ee62d496a0c729062080164082b8,0x128c1ee6b1495a0e629062080166083e0]),
(0xa087984780700e385e06e0dc3ffff000000000,[0x115e3090c0448e0,0x214500c4e644860,0x308ab23c6809c00,0x1058859cd2035e0,0x13d67621b209800,0x38c503224028480,0x20c510c0d241ca0,0x824f119a558d80,0x410c728c520c400,0xbc49019a762160,0x29072340513b900,0x78167621a608920],[575,12871,46,38,18,14,696,1804,6,2,300,308,1664,1536,16831,9,707,49,2200,1692,708,53,2220,2208,1084,25],[0x128c1ee6a92c5a0e62906208016808307]),
(0x100f2143831803982f07c0ffbffff000000000,[0x290d24402714460,0x20623280d243ce0,0x38e22440d2238a0,0x214461c412440e0,0x321e70c40d2c880,0x9e708c92330a0,0x29a012484f1c4e0,0x3882e0410591060,0x215013bc72044c0,0x38a23440c9238a0,0x49073148310401,0x306289008f2b4e0,0x321e7044292b480,0x29247340311bc40,0x292463bc710c000,0x29de2910d104020,0x29a009107113ce0,0x290100c8461bce0,0x29a08248f11bc40,0x29a01220521c4e0,0x29de8248d10c000],[8775,8771,42,38,18,708,10,1544,448,2,1664,188,1936,1800,2064,703,1696,2192,1920,61,1820,700,21,69,1092,1536,2056,2108,1688,65,960,13,836,45,5295],[0x128c1ee6b1495a0e6080a418816a002c5,0x128c1ee6b1495a0e62902018816c002d1,0x128be0d731495a0c72906208016c002d4,0x128c1ee6b1495a0e61882029016e00331,0x128be0d731495a0c7188a408016e00334,0xe9460f6b16a4a0e62906208011a38030,0xf9422c6ad49718a43a06208013c38210,0xf8464b63549719072906208015e38230,0x128c1ee6b16a4a0e62906208017a38610,0x128c1ee6b16a4a0e62906208017c38630,0x128c1ee6b16a4a0e62906208018038e10,0x128c1ee6b16a4a0e62906208018238e30]),
(0x10632113825806983b0670ffbffff000000000,[0x10cc82c4103c880,0x28208304ec1c840,0x39022344af1c900,0x10cd22c42744080,0x196264408e148e0,0x3106f148e809400,0x38de5308920c000,0x390020c4cf44860,0x220070c4d213460,0x31c020c1121bca0,0x3906013d1234420,0x844af71d2250d60,0x39a48090401bca0,0x21e48098af10060,0x40c110924639440,0x39a25241121bc40,0x110e1448a3044c0,0x39208344af1a440,0x11e451900834420,0x10c86440312c8e0,0x49073148310401,0x38cd22c42244080,0x18a482c4303b880,0x122042c4ce1a4e0,0x31c102484f28460,0x1a201148b13b8c0],[8775,8771,42,38,10,452,2,1536,180,188,1696,1800,703,1948,2192,2056,1664,65,2072,1812,13,564,1680,2068,2184,1944,1988,61,688,1560,956,2208,2108,1920,832,33,1476,45],[0x11941ee6ad49620a438c2030816c0021d,0x11849ee5b54961ca34102030816c0024d,0x128c1ee6b1495a0e6290620801700025c,0x128c1ee6b1495a0e62902018817200271,0x108be4b7314969ca31208608016c00274,0x128c1ee6b1495a0e6290201881740028d,0x128c1ee6b1495a0e629062080176002a5,0x128c1ee6b1495a0e629020188178002b1,0x1193e0d72d49620c711483080174002b4,0x12845ee63549594e44182018817200351,0x107c64b63949688a838c8608016c00354,0x128c1ee6b1495a0e62906208017e00370,0x12845ee63549594e44186208017600385,0x128c1ee6b1495a0e629020188184003a1,0x107c64b63949690c74146208016e003b0,0x12845ee63549594e441820188178003c1,0x117ca0d5b949608c541c83080174003c4,0x108be4b731496a0c521c6208016e003e0,0xe9460f6b16a4a0e62906208011c38080,0xf9422c6ad49719072906208013e38280,0x128c1ee6b16a4a0e62906208018638680,0x128c1ee6b16a4a0e62906208018838e80]),
(0x10f02143831803982f043cffbffff000000000,[0x4441bd122c4c0,0x10c25440d2244e0,0x290e61bc520c000,0x4c22c4ef1c900,0x30588900af234e0,0x40cb12484709800,0x395c19105043060,0x29de8248d00b000,0x214461bcf00c800,0x292423402f1b0e0,0x96260107243c40,0x82477a08d2c4c0,0x29248818ec13c60,0x18a4489d100b800,0x31213a90e5c5e1,0x49073148310401,0x19e251490e0c000,0x18a483c4d00b800,0x8248344ef1b440,0x292473402f1b040,0x824643c6d2c480,0x824443c6d344a0,0x29a08248ef1b040,0x18a47440d12b880,0x18a444402e3c4a0,0xa1e7048d12b480,0x8242344ed1bd00,0xa1e70488d2c4c0,0x18a44440d13b8a0],[8775,8771,42,38,18,704,10,2,1664,196,1552,440,2184,1920,1800,2064,703,1564,1824,2056,53,1820,13,2176,69,1560,65,2240,1092,57,960,828,1944,2076,33,5295,45,711,61,29,25],[])]

set_option maxRecDepth 9999 in
private def da_18_5 : Ds := [
(0x1087219883c000f819c5e0ffbffff000000000,[0x31424144f244060,0x80cc2be4410e00,0x310a01a0520c4e0,0x1046c2424679400,0x20c450c4f233d00,0x219e7194520c400,0x867248a133d00,0x3220329c520b800,0x221e61c81113420,0x52ccc2bdd180d20,0x221e5198520c400,0x2090f2c86709800,0x1050c240e501a40,0x20e467a01113420,0x49073148310401,0x316478200e0c440,0x298310487040880,0x322072c81113820,0x221e71c80d0c440],[8775,8771,42,38,22,836,14,6,2,1536,320,1676,316,1812,1920,2068,703,57,1696,1564,2196,49,580,1932,9,2052,65,69,17,1464,61,1824,45,711,33,25],[0xf9460d62d4970c44418a70801740022b,0x117c24b6b94961103118a708016e0030b,0x117ca0d5b9496110628c4708016e00323,0x107c64b63949688a72186102017800329]),
(0x10a321e08318039807c570ffbffff000000000,[0x10c040c4f234100,0x160809c921b040,0x21a051bc520c400,0x418a33c40d24840,0x47213d042c0c0,0x1a20511c920b800,0x82422c10f1b080,0x21a080c4121bc40,0x96060488f1b040,0x1a2071488e04420,0x82468144c1bc80,0x21a080442f1a440,0x18a45820110b880,0x10cc1440b124800,0x49073148310401,0x1a205148910b800,0x4a4340ef14860,0x96070484f23060,0x1a2071480e0c480,0x1a206148910b800],[8775,8771,42,38,10,452,2,1536,192,188,1696,1800,703,1944,2048,2192,1692,2056,53,61,1920,5,1556,1080,2184,1564,944,69,576,1684,2236,1688,1824,828,1940,692,2200,13,45,5295],[0x108c9ee5b149688a70106830417600235,0xf9422c6ad497148641c2018816e0023c,0xf8c24b6b149718481948708016c00247,0xf9422c6ad4970c483142021c16c0024d,0x117ca0d5b9496110629c2018817e0026c,0x128c1ee6b1495a0e62906208018a00295,0x128c1ee6b1495a0e62906208018c002c3,0x117c24b6b949618e54102018818c002cc,0xf8c24b6b1497208629c6208016e00313,0x107ca2c5b949680a7110c11a017600315,0x11849ee5b549615071182020c18400331,0x117ca0d5b949609072988308018400334,0x11849ee5b5496150621c6208017e00343,0xe9460f6b16a4a0e62906208011e38010,0xf84a2c5b549714c72206208014238210,0x128c1ee6b16a4a0e62906208019838610,0x128c1ee6b16a4a0e62906208019a38e10]),
(0x1033203c81e0087870c730ffbffff000000000,[0x188f233cb10a000,0x41de61c0520c400,0x398120c4a81c040,0x80872c06c448c0,0x4c23bcb044860,0x31c832c41213900,0x1922011512334e0,0x40e020c40f3c8c0,0x406203bcd014860,0x419e70443012460,0x10c060c48f448e0,0x49073148310401,0x419e7140710a400,0x40a030442f3a4c0,0x10ce033c9144820],[8775,8771,42,38,26,964,18,1552,692,10,2,1672,444,1816,1920,2184,703,2048,1808,69,65,1984,61,1928,1536,5,188,2080,1968,2200,1476,1680,45,1092],[0xe9460f6b16a4a0e62906208012038100,0xf9460d62d4972062080a439814438300,0x128c1ee6b16a4a0e62906208018e38700,0x128c1ee6b16a4a0e62906208019038f00]),
(0x11582138820e07c031c29cffbffff000000000,[0x31c450bc121c080,0x8910244c53c800,0x20e417a0ec334a0,0x8871240a6048e0,0x411c590c4d0b000,0x4ce3a20491440,0x2922690c4f0b400,0x394821c50f0c800,0x398811c11203c40,0x20e4743c4d330a0,0x29c23008d244480,0x104063c8902c500,0x38828048b124060,0x511348a410ce0,0x39a238144f0a400,0x289e03847234480,0x3960488c4f0a400,0x221e21c8ac3b4c0,0x88033c8d1240a0,0x88043c870344a0,0x221e21c8cc2b4e0,0x10243384b1440c0],[8775,8771,42,38,14,564,1676,6,2,324,312,1548,1792,703,1948,61,2048,1696,2196,1944,1824,65,1684,17,1560,960,2076,2176,708,69,9,49,2228,832,1080,2204,8767,5295,711,29,25,21],[0x10945ee62d49694e41984102017200269,0x10945ee62d4969c862840312018c00361,0x128c1ee6b1495a0e62906208019200368,0x128c1ee6b1495a0e628c4408019400383,0x128c1ee6b1495a0e62906208019600398]),
(0x10ac207883c000f861c54cffbffff000000000,[0x810638872240a0,0x9206144f243c00,0x219e81c4520b400,0x10e043bd0c04820,0x418e42c4520b800,0x4c443cf214460,0x80f243ca21c080,0xa1e72407214400,0x8a2343cd224000,0x80c72407114900,0x10248204cf38ca0,0x38644400a21c0c0,0xa27240cf0a500,0x8a2301cd024900,0x4461c4f223d00,0x4e243cd024860,0x9d05148801c0c0,0x21e72407112420,0x21e61447022420,0x49073148310401,0x467240cf14900,0x41e223408e0c800],[8775,8771,42,38,2,196,1564,960,1688,824,1920,1824,703,2192,1812,2056,1676,2200,2048,1088,5,65,2080,1684,1928,61,572,1820,1680,320,1544,1936,69,688,1548,1816,444,21,1092,45,29,5295],[0xf8464b6354971c851186808017800247,0xf84a2c5b5497186511d040801840024b,0xf9460d62d4971103118a70801840028b,0xf8c24b6b14971ca41206608017800293,0xf8464b6354971d0511864080184002c3,0x128c1ee6b1495a0e62906208019e002d4,0xf8ca0d5b1497206411ca60801780030b,0x10945ee62d496a0e520c4608016a0031c,0x128c1ee6b1495a0e6290620801a400334,0x128be0d73149590662a0e208019e0034c,0xf84a2c5b5497146411cc808016a00354,0xf9422c6ad4971483120c708016a00394,0x117c24b6b949608e430ca808019e00398,0xe9460f6b16a4a0e62906208012238003,0xf8464b6354971844014233a014038201,0xf8464b635497208611c6508015c38203,0x128c1ee6b16a4a0e6290620801b638601,0x128c1ee6b16a4a0e6290620801b838603,0x128c1ee6b16a4a0e6290620801c638e01,0x128c1ee6b16a4a0e6290620801c838e03]),
(0x10b8207883c000f861c51cffbffff000000000,[0x10460240b243ce0,0xa1f201e2480c40,0x199e7214520b400,0x408911c0d209c00,0x41a03894520b800,0x20e467944d0b000,0x28dc19110c334e0,0x8c30a0912c8e0,0x1050704871340a0,0x41e23814520b800,0x41e23818520b800,0x31213a90e5c5e1,0x8905048f134080,0xa246100f0244a0,0x102430a0f0244c0,0xa1e50487114080,0x121e50c81124060,0x120030c8f134080,0xa1e60487114080],[8775,8771,42,38,14,564,1676,6,2,324,316,1548,1920,1824,703,57,2048,1820,1688,1932,2176,1812,1684,1088,17,824,2208,2228,9,69,944,2080,692,2096,5295,33],[0x128c1ee6b1495a0e62906208019c002d8,0xf9460d62d4972083118a70801720030b,0xf9460d62d49720c53840418818c00323,0x128c1ee6b1495a0e6290620801a000338,0x128c1ee6b1495a0e6290620801a200358,0x12845ee635495a0c7290620801a200398]),
(0x10b820788330033861c51cffbffff000000000,[0x121f201e2509a00,0x887123d05048c0,0x9a1201627121e0,0x3920590c4e0b000,0x11a05891e80c800,0x104901c4f201900,0x30de7290520b400,0x40e05390520b800,0x7c4ab341a148140,0x291e690c4d0b000,0x121e7340b20c400,0x21e7340b112420,0x88c4048ef44460,0x41e258103213800,0x49073148310401,0x41e2480c4e0a400,0x12245080f134080,0x118240490f1c4e0,0x118070c86f2c480,0x40246104b124060,0x1024f41a0409620,0x3162478c4d0a400],[8775,8771,42,38,14,564,1676,6,2,324,316,1548,1920,1824,703,2048,1688,1820,1968,1556,1088,17,1684,65,2228,2176,828,2232,69,9,61,688,1944,8767,711,2096,1472,45,25,21],[0x128c1ee6b1495a0e6290620801a6002d8,0x128be0d73149598a8390620801a600338,0x128c1ee6b1495a0e6290620801a800358,0xf8464b63549720c7290620801a2003e0,0xe9460f6b16a4a0e62906208012438007,0xf8464b63549714c72040312013238201,0xf8464b63549714e82040618815638203,0xf8464b63549720c72906208016438207,0x128c1ee6b16a4a0e628c410101aa38601,0x128c1ee6b16a4a0e628c440801ac38603,0x128c1ee6b16a4a0e6290620801ae38607,0x128c1ee6b16a4a0e628c410101b038e01,0x128c1ee6b16a4a0e628c440801b238e03,0x128c1ee6b16a4a0e6290620801b438e07]),
(0x1198207883c000f861c19cffbffff000000000,[0x104f2444802c0c0,0x11de50a0921c000,0x208650810f348e0,0x39a03414520b800,0x104c02c071448e0,0x104801c0af448e0,0x20d013bcd213000,0x219e7194520b400,0x809031e4341440,0x31213a90e5c5e1,0x49073148310401],[8775,8771,42,38,30,1088,22,1684,836,1564,14,6,2,316,2176,1932,1812,2048,703,1676,65,2076,9,1920,69,1820,572,61,2196,5295,45],[0xf8ca0d5b14970404418a718817e0022b,0xf9460d62d4971101018a718817e0028b,0xf8464b63549711062840718817e002a3,0xf8c24b6b149708e430ca102019e002a9,0x10945ee62d496a0c7290620801a2002b8,0x107c64b639496a0c419ca20801a2002e8,0x108be4b731496906831ca20801a2003a8,0xe9460f6b16a4a0e62906208012638007,0xf9460d62d4970c410148732013a38201,0xf9460d62d4970c410148839815a38203,0xf9460d62d49718a41a0e208016638207,0x128c1ee6b16a49cc520c410201ba38601,0x128c1ee6b16a49cc520c480801bc38603,0x128c1ee6b16a4a0e6290620801be38607,0x128c1ee6b16a49cc520c410201c038e01,0x128c1ee6b16a49cc520c480801c238e03,0x128c1ee6b16a4a0e6290620801c438e07]),
(0x186402107827006383e07fcffb7fbf000000000,[0x21a2828c5009c00,0x1140709a241c900,0x1141221e2341820,0x45073148310401,0x290f13385044860,0x3888f1c4c809400,0x104f13347243c00,0x118e80486f204a0,0x2185041e4128060,0x19a30448e1208a0,0x1046f248e5020c0,0x891a540c4e0ac00,0x444230384b2b480],[327,12867,808,1604,46,804,18,14,696,6,2,1920,2060,9,707,2076,1948,33],[0x11941ee6ad8a4a0a438c4608017a2081b,0x128c1ee6b16a4a0e6290620801ca20887,0x11941ee6ad8a4a0c7188a40801862088b,0x1193e0d72d8a4a0c72040311418620899,0x128be0d7316a4a0e61040520c1ca208b8,0x10945ee62daa49cc41890101419820989]),
(0x186c02107827006383e07fcffa7f3f000000000,[0x19e282185009400,0x208e00c4c51c900,0x1904129e2644800,0x280f23450408c40,0x31c251410f1c880,0x45073148310401,0x39488198520c000,0x395e3310520c000],[455,12867,46,38,932,26,1304,20807,18,14,6,2,2060,696,1804,1604,21,707,1724],[0x11941ee6ad8a4a0a438c4608017c2081b]),
(0x18e402107827006383e07fcdfb7fbf000000000,[0x21a2828c5009c00,0x20412394481c4c0,0x2002341cb2144c0,0x3888f1c4c809400,0x395e3310520c000,0x31c231400f248a0,0x45073148310401,0x1048f2b4d102240,0x891a540c4e0b000,0x44425038ec1b480,0x1046d24a2641400,0x290e11ca2644040,0x194100c8e830880],[327,12867,812,1604,808,18,14,696,6,2,1432,2060,42,804,38,707,9,1920,964,1948,2076,33],[0x11941ee6b16a4a0a438c460801802101b,0x128c1ee6b16a4a0e6290620801cc21087,0x11941ee6b16a4a0c7188a40801882108b,0x1193e0d7316a4a0c72040311418821099,0x128be0d7316a4a0e61040520c1cc210b8,0x10945ee6356a49cc41890101419a21189]),
(0x18ec02107827006383e07fc9fa7f3f000000000,[0x19e282185009400,0x88d2444e028c80,0x114120a06721a20,0x512214d110ce0,0x819cf91d4559120,0x45073148310401,0x7c8eb3360150920],[455,12867,42,38,932,26,1432,18,14,696,6,2,2060,9,1920,707,1724,1808],[0x11941ee6b16a4a0a438c460801822101b]),
(0x19e402107827006383e06fcdfb7fbf000000000,[0x21a2828c5009c00,0x443214f134900,0x20412388a3444c0,0x3888f1c4c809400,0x45073148310401,0x1c2411a2f1c8a0,0x29dc021a3044860],[327,12867,816,1560,812,38,804,46,42,33,956,9,6,2,18,14,1920,964,2076,707,21],[]),
(0x19ec02107827006383e04fc9fa7f3f000000000,[0x19e282185009400,0x11e26284041c900,0x288921850601e20,0x45073148310401,0x39488198520c000,0x88ad23d0689c00,0x93ceb3360060520],[455,12867,46,42,38,932,26,1560,18,14,696,29,704,6,2,9,1920,33,707,2060,21],[])]

set_option maxRecDepth 9999 in
private def da_18_6 : Ds := [
(0x107820b88270063851c61cffbffff000000000,[0x104b023d1231c00,0x11e038990f0c800,0x88af244c83c800,0x88b1240e604900,0x121e5898303c800,0x11e047a03234400,0x8904048f12c060,0x3d07844c90a840,0x408712c0e60c800,0x120b01c4c70c800,0x118050c90723c60,0x49073148310401],[8775,8771,42,38,18,14,692,1676,6,2,324,316,1548,1920,61,1824,21,1804,1692,2048,65,703,2104,2096,49,956,1860,69,1088,2180,816,9,2228,8767,5295,45,711],[0xf8464b6354971cc520d020801960020f,0x108c9ee5b1496a0c5390620801a6002d8,0x108be4b7314969905390620801a600358,0x107c64b63949698a8390620801a600398,0xf8464b63549720e620ca20801a0003c8,0xe9460f6b16a4a0e62906208012c38007,0xf9422c6ad4971cc5104041a012e38201,0xf9422c6ad49720e51040620c15438203,0xf8464b63549720e61040520c16238207,0x128c1ee6b16a4a0e6104041941ce38601,0x128c1ee6b16a4a0e61040520c1d038603,0x128c1ee6b16a4a0e6290620801d238607,0x128c1ee6b16a4a0e6104041941d438e01,0x128c1ee6b16a4a0e61040520c1d638e03,0x128c1ee6b16a4a0e6290620801d838e07]),
(0x18700203c81e0087870c7fcff9feff000000000,[0x398a8240510b800,0x2902038cd212220,0x80c33bc9214100,0x145123806429820,0x45073148310401,0x88078a0a333c80,0x18831434cf2c880,0x299a121c6e8c840,0x31d110b8522c080,0x10c2d04a2f2a080,0x194888c8223b4c0,0x4008f2c06609e40,0x38090148c540c20,0x22301c8c4094e0,0x31e282404e0ac00,0x18a2823cad0ac00],[327,12867,1064,1604,46,1060,26,952,18,10,2,1808,2072,1920,707,13,2048,21,1928],[0x11941ee6ad8a4906241cc508019820817,0x11941ee6ad8a4a0e62906208018e20833,0xf9460d62dca49c88080c518818620847,0x10945ee62daa490e81882029817a2084d,0xf9460d62dca490c829c2018819820853,0x11941ee6ad8a48107314830881b620855,0x11941ee6ad8a49107188c50801aa20874,0x1093e2c72daa49020188e829817a208c5,0x11941ee6ad8a4a0e6290620801ba208cc]),
(0x18603203c81e0087870c7fcffbf9fc000000000,[0x398a8240510b800,0x3062029d0314880,0x398110b8502c880,0x288e020c32444c0,0x8066140b243ce0,0x414020c4f2190c0,0x45073148310401,0x384c5448401c080,0x286323806620900,0x38090148c540c20,0x400501c8c4094e0,0x899a821cae1ac40,0x20dc0888ed32ca0],[455,12867,46,38,164,2,1280,20807,26,18,10,2072,952,1816,57,1928,1092,707,1680,1604,1724,21,1088,33],[0x11941ee6ad8a49107188c50801ac20874,0x11941ee6ad8a4a0e6290620801bc208cc,0xf9460d62dca49cc80806229017c2094c,0x10945ee62daa49106394430801b820954,0xf9422c6adca49c62080c829017c209c4]),
(0x18607207883c000f861c7fcffbf1f8000000000,[0x39a044144e0c400,0x310430c4083c8a0,0x198f240a20204a0,0x8868240b23bc00,0x3a0a13408e14800,0x3110538c520c400,0x4e443cd01c840,0x2924730c510b400,0x89da81b88b2b0c0,0x10070248e509900,0x2a1a089cce22c60,0x90ef4486601440,0x291c088d0d3acc0,0x2050f30e4511c00],[583,12867,46,38,30,22,14,6,2,292,572,1280,20935,2076,1088,53,9,1932,1812,61,1684,1080,1820,1676,1972,707,25,1928,33],[0x11941ee6ad8a4a0e4198a20801ae208e8,0x11941ee6ad8a4a0e6290620801be20998]),
(0x18f00203c81e0087870c7fc7f9feff000000000,[0x398a8240510b800,0x284928a0c038860,0x21e460222518440,0x88078a0a333c80,0x419e409c7214000,0x18831434f22bc80,0x188a823cd20b400,0xa230248c500ce0,0x214e3334328b840,0x31e282404e0b000,0x404c33c850200a0,0x1c72315020c480,0x290c88c80e09c60,0x18a2823cad0b000,0x31ca01222324820],[327,12867,1068,1604,1064,26,952,18,10,2,1440,1060,42,2072,38,707,21,196,13,1920,1928,2052],[0x11941ee6b16a4906241cc508019a21017,0x11941ee6b16a4a0e62906208019021033,0xf9460d6396a49c88080c518818821047,0x10945ee6356a490e8188202981802104d,0xf9460d6396a490c829c2018819a21053,0x11941ee6b16a48107314830881c621055,0x11941ee6b16a49107188c50801b021074,0x1093e2c7356a49020188e8298180210c5,0x11941ee6b16a4a0e6290620801c0210cc]),
(0x18e03203c81e0087870c7fcfe3f9fc000000000,[0x398a8240510b800,0x190282c40734840,0x4e233cb21c100,0x41466208110c8e0,0x306202a04724860,0x120060c4a323ce0,0x188110b4f223ca0,0x45073148310401,0xa050248c500ce0,0x504148cf38ca0,0x899a821cae1b040,0x404c33c850200a0,0x20dc0888ed330a0,0x404b023ce390800],[455,12867,42,38,164,2,1408,26,952,18,10,1808,57,21,692,2072,1680,1092,707,1088,1928,33],[0x11941ee6b16a49107188c50801b221074,0x11941ee6b16a4a0e6290620801c2210cc,0xf9460d6396a49cc8080622901822114c,0x10945ee6356a49106394430801c821154,0xf9422c6b96a49c62080c8290182211c4]),
(0x18e07207883c000f861c7fcfc3f1f8000000000,[0x20620408a61c8e0,0x1c45404d224060,0x219e7194520b400,0x315043b4311b800,0x190311351233ca0,0x321a289c922b860,0x21a4119511134e0,0x418921945109c00,0x104cf2c08801e40,0x2a1a089cce23060,0x291c088d0d3b0c0,0x4183101072388a0],[583,12867,42,38,292,1416,30,1088,22,14,2,6,1684,824,1408,1820,1932,1972,9,45,2076,1676,572,25,707,1860,1700,9007,33],[0x11941ee6b16a4a0e4198a20801b4210e8,0x11941ee6b16a4a0e6290620801c421198]),
(0x19f00203c81e0087870c3fc7f9feff000000000,[0x398a8240510b800,0x100f2444a409860,0x310f1194520a000,0x88078a0a333c80,0x80671409233d00,0x41de40987214000,0x45073148310401],[327,12867,1072,1568,1068,38,1060,46,42,21,18,696,13,10,2,196,707,29,26,2048],[]),
(0x19e03203c81e0087870c7f0fe3f9fc000000000,[0x398a8240510b800,0x3062029d0314880,0x188d23948088500,0x5b00d0b9f04c940,0x50510ccf248e0,0x398a12405243800],[455,12867,46,42,38,164,2,1536,26,952,5,960,18,21,10,2072,13,1928,1092,1952,1724,1812],[]),
(0x19e07207883c000f861c7e0fc3f1f8000000000,[0x3a0a2340910b800,0x41c2314412218a0,0x18620209062c8e0,0x21c120c44619500,0x6260d0c9e250160,0x82980d67521e0,0x40c81298513c800,0x1400a0c9e859d80,0x18486008f243ca0,0x45073148310401],[583,12867,46,42,38,30,22,14,6,2,292,572,9,1088,1536,2076,1932,17,49,1588,1592],[]),
(0x11b020f082e0047843c13cffbffff000000000,[0x180cf448e411420,0x4082700cd22c080,0x188cf2c0f20a000,0x188b123cd209c00,0x3082800cf22c480,0x395e09106d13020,0x416009106e13020,0x316209106e13420,0x18828048903bcc0,0x460f5a92310401,0x10644180b133ce0,0x18247105112c080,0x49073148310401,0x3882800cd22bc80,0x188040c90f2c4c0,0x10c070c88f2c500],[8775,8771,42,38,18,692,1680,10,6,2,452,444,1552,1920,1824,2176,53,703,1692,57,2048,49,1816,13,61,1088,1732,69,2228,956,836,1808,2096,65,8767,5295,45,711,21],[0xf9422c6ad49718a41a0e208019200217,0xf8464b63549718a720c410201a600271,0xf9460d62d49718e520c410201a6002b1,0xf9422c6ad4971cc520c410201a600331,0xf9422c6ad4971cc520c4102019c003c1,0x128c1ee6b1495a0e6290620801da003d0,0xe9460f6b16a4a0e6290620801303800f,0xf9422c6ad4971cc520c4102013638201,0xf9422c6ad49720e60806229015838203,0xf9422c6ad4971cc520d0208016038207,0x128c1ee6b1495a0e6290620801de3820f,0xf9422d72d8a49cc520c410201dc38601,0x128c1ee6b16a4a0e6290620801e038603,0x128c1ee6b16a4a0e620ca20801e238607,0x128c1ee6b16a4a0e6290620801e43860f,0x128c1ee6b16a4a0e620c410141e638e01,0x128c1ee6b16a4a0e6290620801e838e03,0x128c1ee6b16a4a0e620ca20801ea38e07]),
(0xa087c04732000dc05e03fc7fbffff000000000,[0x221e728c5109800,0x29008104ef34860,0x214510c0c744860,0x221e628c5009c00,0x2924640c510c000,0x410e628c520c000,0x2a0861c81014420,0x20c5109a402bd00,0x410c728c520c400,0x104087c88d3b8c0,0x2a0871c810144c0,0x105e80486e234a0,0x824613d0e3b4a0],[319,12871,1072,1340,38,1068,18,14,704,6,2,2188,1792,9,2232,711,1568,53,46,700,57,2060,29],[0x117c24d7292b6150720cc20801ce0820f,0xf8464c6a92b710c7081051881aa0824b,0xf9422d5a92c718e8290620801ca08278,0xf8c24d6292b710e6081051881aa0828b,0xf84a2b6a92c71907290620801ca082b8,0x128c1ee6a92c5a0e61040520c1dc082c3]),
(0xa0f0c00f32000f8043c3fc7fbffff000000000,[0x11424198ef04900,0x3d073148310401,0x188ee345f20a000,0x3a1f230c4509000,0x414e3310520c000,0x40467100d22c480],[319,12871,2116,1072,1340,38,1068,26,22,18,960,10,6,2,1792,711,1604,57,13,2176,53],[0x107ca2b7292c698a41a0e20801ca08217,0x1093e2e5a92c698e2080a41a01ca08271]),
(0x1087a04781700a386e05e0ffbffff000000000,[0x29030144e61c900,0x214510c0d219d00,0x40825018923bc60,0x291071b8510c000,0x2a1c1818723c480,0x20e4e41e22804a0,0x2a031140c724860,0x3088f1c90709400,0x291071c81134040,0x104053490f1b480,0x29e221c8ce24100,0x321a478c510a400,0x418450c41223c60,0x80b223ced41840,0x49073148310401,0x30a21900af23460,0x394861c81013820,0x2924640c510c000],[8775,12867,42,38,18,14,708,6,2,1536,308,696,1664,1804,703,2188,69,1564,2200,1688,49,836,9,1952,2228,61,21,1596,1844,2240,2236,53,12863,65,45,711,33,25,1092],[0x128c1ee6b1495a0e61040520c1ec002c3,0x128c1ee6b1495a0e6290620801fa20278,0xc8c1d27b56a498e81040520c11224078,0xd9460f7316a4a0e6290620800ea30138,0xe9460f6b16a4a0e62906208011838100,0xf8464b63549720c72906208013438300,0x11849ee5b58a49907290620801ca38700,0x11849ee6356a49907290620801cc38f00]),
(0x1900f20f082e0047843c7c0ffbffff000000000,[0x188d02bd070c800,0x180af21d8809840,0x414e3310520c400,0x188060c8f0430a0,0x40c27008922c0c0,0x10c27048af34100,0x1882404910330a0,0x184e40090f348a0,0x88902bd071b400,0x8cf02490511800,0x100af340e81b820,0x31240394710b440,0x320822c8111b820,0x31501248ee14460,0x49073148310401,0x587811e912860],[12867,12863,22,18,824,1808,10,6,2,42,38,432,711,1536,820,1680,1948,1840,1824,53,49,69,1088,25,1856,1588,1476,65,57,13,61,45,707,956,33,29,1860],[0x128c1ee6b1495a0e4198a20801ee00217,0x128c1ee6b1495a0e520c410181f000271,0x128c1ee6b16a4a0e520c410181f200671,0x128c1ee6b1495a0e4198a20801f401217,0x128c1ee6b1495a0e520c410181f602271,0x128be0d7314959d0520c410181f604271,0xe83d928b56a49cc2080a41a015206071,0x128c1ee6b1495a0e520cc20801f808287,0x128be0d7314959d0520cc20801f810307,0x11941ee6ad49620e6290620801de203b0])]

set_option maxRecDepth 9999 in
private def da_18_7 : Ds := [
(0x687a04781700a386e07fcffaf178000000000,[0x290500c4e61c900,0x105464a1b279c00,0x39126194500b800,0x105f201da652120,0x1c430b90a2a480,0x2a1c0818923c460,0x1064869dea32400,0x29061448d014400,0x896869dea32400,0x28e513a1c680880,0x102480988f2b460,0x2924640c510c000,0xbced009664a140,0x190f12a1c190200,0x1024609c8a2a500],[12871,12867,18,14,6,2,308,1664,46,38,292,8875,696,1804,703,1952,9,1280,2084,1688,1308,41,1844,61,2228,1092,2236,2240,711,25],[0x1093e2c7292b69cc81040520c1f608307,0xf9422c6adca4a0c71040520c1f208907]),
(0x186182087820e07c05e07fcffbcfe7000000000,[0x3122728c500a000,0x120800c4663c8a0,0x47111912290e0,0x29c24308111c900,0x120811c4c7048a0,0x20c2f140f2320a0,0x1924783d0a324a0,0x20c500bd1229cc0,0x1980f448e2204a0,0x192487c0ea2a4c0,0x19a412144f3c100,0x3147122c1043ce0,0x880480acce3b4a0],[455,12867,46,38,548,14,1292,20807,22,6,2,312,2080,1792,9,836,1940,53,707,57,1724,2068,33],[0x11941ee6ad8a4a0e5310620801d020827,0xf9460d62dca498e4404051881ac208a3,0xf9422c6adca49cc4404051881ac20923,0x11941ee6ad8a4a0e3104062901e020983]),
(0x1860720b88270063851c7fcffbf1f8000000000,[0x190480c4053c8c0,0x88902bd0734800,0x21c32044462a060,0x21862414323c400,0x30827400901c8a0,0x30243104af440e0,0x104af240f232000,0x2924638c510b400,0x314f2190510a000,0x2a05101c61248c0,0xa487c0ea0a4c0,0x7c0ea3244c0ac00,0x88c53c90023c60,0x195608910e3b4c0],[583,12867,46,38,292,6,2,1280,18,14,692,696,1676,1804,1948,948,53,1856,21,2080,1604,2072,1724,836,703,1344,57,1944,1732,33],[0x11941ee6ad8a4a0e6290620801d220878,0xf9460d62dca498e8290620801ae208d8,0xf9422c6adca49cc8290620801ae20958,0x11941ee6ad8a4a0e5310620801e220998]),
(0x1860f20f082e0047843c7fcffbe1f0000000000,[0x102491854579a00,0x21c511a240304a0,0x104f03250419400,0x10d27521f004820,0x188d02bd1209c00,0x414e3310520c400,0x1054849e0f04860,0x100af340e81b820,0x311a32a0113b840,0x18448900ca224a0,0x927521f00ac60,0x94849e0b1bc20,0x8127811eb1b040,0x89487920b02460],[12867,12863,22,18,824,1808,10,6,2,46,38,420,711,1280,820,1680,1828,1948,57,41,1824,1856,1332,1088,65,25,69,13,61,1860,707,49,1724],[0x128c1ee6b16a4a0e4198a20801fc00817,0x11941ee6ad8a4a0e6290620801e4209b0]),
(0x18e4020b88270063851c7fcdfb7fbf000000000,[0x408901c4c709400,0x912394c324420,0x1c4c80482521c40,0x3888f1c4c809400,0x290668c80e0b440,0x384c8100b223c60,0x30647100b023c60,0x404c7100b224060,0x308070c89043ca0,0x214668c80e3b500,0x88ca82304e0b400,0x308040c86f2c100],[327,12867,812,1604,808,18,14,696,6,2,1432,2048,42,804,38,707,324,21,1804,1920,53,57,33],[0x11941ee6b16a4a0e5104041981d421039,0xf8c24c6b96a49d061040520c1cc21087,0x10945ee6356a4a0a438c410181b021099,0xf8ca0d6396a4a0e61040520c1cc21107,0x1093e2c7356a4950438c410181b021119,0x11941ee6b16a4a0e5310620801e621198]),
(0x18e182087820e07c05e07fcf3bcfe7000000000,[0x3122728c500a000,0x30403890e22c900,0x120811c4c7048a0,0x118722442041ca0,0x288c008e243c900,0x3122828c4f09c00,0x21a47194500bc00,0x192487c0e92acc0,0x20cc22c81043ce0,0x3110728c520c000,0x190a2349103bc20,0x20cc12c81013d00,0x880480b0ce3b4a0],[455,12867,42,38,548,14,1420,22,828,6,2,1792,9,2068,836,707,1940,57,53,33],[0x11941ee6b16a4a0e5310620801d621027,0xf9460d6396a498e4404051881b2210a3,0xf9422c6b96a49cc4404051881b221123,0x11941ee6b16a4a0e3104062901e821183]),
(0x18e0720b88270063851c7fcfc3f1f8000000000,[0x194271440434900,0x3947230a2140080,0x198813945244400,0x394d2190510a000,0x30a20404853c860,0x1188f2c0e804820,0x388033051223ca0,0x290231441239900,0x8af240f232020,0x8803919103bca0,0x35c219a0852c01,0x4aa005c9ec0b840,0x308902a24309c00,0x8080f905664a140,0x195808910e3b4c0,0x19451090c03c900],[583,12867,42,38,292,1416,18,14,692,2,6,1676,696,1408,1804,21,1948,1972,57,1856,53,1088,2072,964,9,828,836,707,1944,1824,320],[0x11941ee6b16a4a0e6290620801d821078,0xf9460d6396a498e8290620801b4210d8,0xf9422c6b96a49cc8290620801b421158,0x11941ee6b16a4a0e5310620801ea21198]),
(0x18e0f20f082e0047843c7fcf83e1f0000000000,[0x188d02bd1209c00,0x80902a12719840,0x18a0b049e848540,0x414e3310520c400,0x1880a0c9e559920,0x1864a7812281d60,0x4a0f5a92310401,0x4ac6c0b9e080940,0x100d023d0d19c20,0x892851e0c03c60,0x526425b06d7ba00,0x5474a1f01b040],[12867,12863,22,18,824,1808,10,6,2,42,38,420,711,1408,820,13,1948,1828,1680,45,1460,1824,25,65,61,1860,1724],[]),
(0x19e4020b88270063851c6fcdfb7fbf000000000,[0x408901c4c709400,0x4d21c4472a080,0x2904040472898e0,0x3888f1c4c809400,0x9c4401a3243c60,0x404c7100b224060],[327,12867,816,1560,812,38,804,46,42,29,956,21,18,14,6,2,324,707,33],[]),
(0x19e182087820e07c05e079cf3bcfe7000000000,[0x3122728c500a000,0x30403890e22c900,0x120811c4c7048a0,0x314921c44708100,0x62c6d239f24c140,0x310e828c520bc00],[455,12867,46,42,38,548,14,1548,22,828,17,832,6,2,9,1792,836,707,572,33],[]),
(0x19e0720b88270063851c7e0fc3f1f8000000000,[0x5256160e0e03440,0x1911238a20284c0,0x1060b7c92051980,0x525815c9ee13400,0x39503310520c400,0xbd466024b82440],[583,12867,46,42,38,292,1544,18,14,692,2,6,1676,696,9,1536,2080,1948,2072,49,1804,1944,21,1732,320,836],[]),
(0x3087a04781700a384e05e0ffbffff000000000,[0x104ad23cf232000,0x39586190500b800,0x2910638c520c000,0x119836a0f20bc00,0x1048f2b51231c00,0x18ef1a1a409440,0x1a0510c0c728080,0x88c4048ef1b4a0,0x415e3310520c400,0x11988695f209c00,0x2a031140c724860,0x1a1c6844ea2a480,0x28c81920d0144e0,0x30647100af23460,0x2924640c510c000,0x388080c8cd230a0,0x80ef11984921a0,0x1a1c2818b1224e0,0x21430144f241860,0x388030c90d230a0,0x20c123c4462b900],[12871,12867,18,14,6,2,304,1536,42,38,696,703,1804,1088,1952,1844,1688,1820,29,65,53,960,1596,21,69,61,1988,9,711,33,25],[0xf8324b8b549714c81040720c1f4022c3,0xf9422c6ad49720c71040520c1f608307,0xc73e0d8c96a49d062906208015209107,0xf9460d62d49720c5390620801f410398,0xf8b64b8314971cc8290620801f620278,0xf849d16356a49d061040520c15224078]),
(0x18f00200f81e008787c07fc7f9feff000000000,[0x2c4c021c500b860,0x3451218880284e0,0x118e1194088c880,0x45073148310401,0x414e3310520c000,0x188ed33e320a000,0x40467100d22bc80],[327,12867,2108,1068,1604,38,1060,42,1440,26,22,18,6,2064,29,10,2,707,57],[0x108c9ee6356a498a41a0e20801cc21017,0x108be4c7356a498e2080a41a01cc21071]),
(0x19f00200f81e008787c03fc7f9feff000000000,[0x11431302441a0e0,0x45073148310401,0x414e3310520c000,0x90c5100e88c860,0x40467100d22bc80],[327,12867,1984,1072,1568,1068,46,38,1060,42,26,22,18,952,1808,10,6,2,13,1920,1088,707,1664,29,2064,1724],[]),
(0x2087984781700a385e06e0dc3ffff000000000,[0x214510c0c71c900,0x88c4048ec2ac60,0x291071c81134040,0x808f1a167114c0,0x1058859ded34800,0x2150019831148e0,0x880d349657a180,0x40c5139a4028480,0x30a219018479560,0x7b10d32c520c400,0x48cd089e561160,0x818859ded32440,0x29e221c8ce24100],[8775,12863,46,38,18,14,708,6,2,1664,300,1804,696,707,1536,2220,1692,2188,69,49,952,21,308,65,61,9,711,25],[]),
(0x2078984781700a3861c6e0dc3ffff000000000,[0x88d10496479580,0x41c450c0d21c480,0x408b123cf209800,0x1058859df234400,0xc4c9101877a160,0x81855a25133c40,0x104911bceb01900,0x28c2d140c722240,0x9de58990c02c40,0x824779a2b43040,0x2a1d239a0218480,0x2150d39a0190060],[8775,12863,46,38,18,14,692,1676,6,2,300,696,707,1536,2176,1804,69,1688,1836,57,1952,1820,49,324,9,1972,2232,21,711,1728,61,33,25],[0xd945ee5b20a49d06290620801f620887,0xe9422f6b16a4a0c71040520c14828107])]

set_option maxRecDepth 9999 in
private def da_18_8 : Ds := [
(0x678984781700a387fc6e0dc30f87000000000,[0x32c8f1b04a0a400,0xc4d20096879d80,0x291474a1c684860,0x18450a50c1ac80,0x2160271a4a3a460,0x538d0924ac22c60,0x5033c8c22c480,0x408050c8d123c60,0x63d713344a0a400],[12871,12863,18,14,696,1804,6,2,46,300,38,676,707,1536,1292,21,1836,49,1952,1956,1820,41,1304,1604,2232,2236,61],[]),
(0x1887b04781700a386e04e0bc3ffff000000000,[0x104ac23cf232000,0x1048f2b10331c00,0x80e51186c24900,0x32024144f22bc60,0x415e3310520c400,0x1058869deb34800,0x1064b30184695e0,0x2a1c680a271c880,0x1a1a72145109800,0x89c63808b2b060,0x106443006d3b0a0,0x11965648ef0b400,0x290ce41e2018a40,0x824c11964795a0,0x88cb04988695e0,0x996863ced12400,0x22ca93a1c018a00],[12871,12863,18,14,696,1804,6,2,38,300,1408,711,308,1664,1952,9,1840,1820,49,1564,940,69,2200,45,1844,53,1472,816,61,25,2236],[0x128c1ee6b16a4a0e6290620801fe08307,0x128c1ee6b16a4a0e62906208020008907]),
(0x607898478170083861c6e0dc3ffff000000000,[0x2144e0c0c83c860,0x8049345875a1e0,0x144d20058859de0,0x32c8f1b04e0b400,0x1058859de604a20,0x1058859df234400,0x8a320198879d60,0x38c30321c0208a0,0x18440b4ef2b060,0x290ed19a00905c0],[12871,12863,18,14,692,1676,6,2,46,300,38,707,1536,25,1084,1592,1836,1560,2080,1820,9,49,2116,824,1088,21,61,33],[0x128c1ee6b16a4a0e62906208020220887]),
(0xa17098f0801e0f8023c43c87bffff000000000,[0x188d12c0f20a000,0x314e32480c12c20,0x21dc32984c0ac00,0x31da37c90c2ac80,0x18245104d13c100,0x414e3310520bc00,0x3124b29da878d80,0x215885b4ea325e0,0x3164d39163609e0,0x38048184d2244a0,0x891340ed1a020,0x248ed315e360960,0x418a32480f13420,0x29172620c7781a0,0x188b1248e809800,0x214c93b5e05a180],[12871,22,18,820,1680,10,6,2,46,38,812,8883,440,1792,703,49,1552,2220,1696,964,57,25,16963,69,61,1564,1088,1844,53,1592,1724,29,711,33,1340],[0x128c1ee6a92c5a0e520c4101820400271,0x11941ee4b58a5a0c2080a419c1fe00a71,0xb63e0d8ba4a4a0e520c4101820002871,0x128c1ee6a92c5a0e629062080206083b0]),
(0x877098f0801e0f807fc43c8791e8f000000000,[0x291e051d2c32d00,0x3152752d0c7c880,0x291e062169328e0,0x11c65080d224500,0x2066088b03c880,0x7a4ed2a96662080],[711,46,38,22,18,804,1296,812,10,6,2,440,41,1792,1336,1828,1836,1552,49,1592,16959,13,964,2080,1728,2204,25],[]),
(0x10878e4781700a387fc5e0dc371b8000000000,[0x4ac11619a178940,0x88af21a4740c00,0x896851dec048c0,0x30c251440942880,0x310a11a012144e0,0x4bd9101a4258540,0x4145009e4620060,0x21e228024e28d00],[8775,12863,42,38,1476,944,18,14,6,2,292,1536,696,9,1804,1952,21,2188,69,2212,45,1828,1408,707,1820,2208,2200,25,1988],[]),
(0x91708ef0801e0f807fc23c87a1f0f000000000,[0x21d807a50b328a0,0x315485b0f27a480,0x79168530e92b4c0,0x2992851d8b7c880,0x2066088b03c880,0x21dc32984a0a400,0x11c65080d224500],[12871,22,18,816,1552,10,6,2,42,38,804,8879,440,25,1424,45,2212,707,2204,1568,964,13,1088,33,8891],[]),
(0xa087864730700ff85e071ce3b71b8000000000,[0x100862bc613c900,0x3090938de401420,0x105474a1a67c800,0x21431140d241c60,0x44d32de450d20,0x92851c2d7c8c0,0x28e478c0cc42c80,0x104c5048e91a880,0x8acd09308a1a4a0,0x3ccd089c849d40,0x50d31d23115e0],[575,12871,46,684,18,14,1548,38,6,2,292,308,1664,1280,9,41,2212,2208,16963,1304,1692,708,61,2100,711,1092],[]),
(0x20f04143331805e043c1cc39bffff000000000,[0x4441bd122c4c0,0x290e61bc520c000,0x1c4f21220158180,0x122113818419560,0x444f21386c0ac00,0x3c1121346461560,0x4c22c4ef1c900,0x21422040d23bc60,0x348050b50f3b880,0x189063c82b230a0,0x5b04a1c92782220,0x809b138d2461560,0x5b04a1a64889e00],[8775,8771,46,38,18,704,10,428,2,1792,196,1680,2184,703,1544,2056,2176,1692,13,1568,1816,49,65,1092,448,2116,69,5,1824,700,33,29],[]),
(0x21584138320e063829c3e07c3ffff000000000,[0x8a048a24b3b000,0x398450bc101c880,0x8a120222759980,0x40d855904e0b400,0x8871240a6048e0,0x21e40199050bc40,0x5b1424a20d03820,0x396088904f0c800,0x1910793c4e2b4c0,0x398811c11203c40,0x2922690c4f0b800,0x145100482561d60,0x394821c50f0c800,0x62c4a0a64880220,0x11c24048d144060,0x192417a0ee2b4c0,0x89268a20c3ac00,0x221e21c8ae3b4c0,0x3120590c4f0b400,0x39a238144f0a400],[8775,8771,46,38,14,568,1804,6,2,300,324,1676,1536,703,2048,9,2204,1824,1688,2176,2076,69,960,1812,65,2108,708,1948,49,1852,1836,12863,1944],[0x128c1ee6a92c5a0e62906208020800398,0xe9460f6b16a4a0e62906208010630087]),
(0x21584107327007c029c31c63bffff000000000,[0x887123ca6048e0,0x1a2022c8cb3b080,0x2902c0410619d60,0x24112195a661d60,0x80e4289121c4c0,0x1c109215a759980,0x104063c88f2c500,0x1a2462144c0ac00,0x88043c86f344a0,0x411c3915a158980,0x39a23794520c000,0x4ce3a1e591040,0x5b06a2264869600,0x9450f2b8ec12c20],[8775,8771,46,38,14,556,12863,6,2,324,1676,312,1792,2060,17,1568,65,2176,2076,1688,2220,1548,711,69,49,1076,2204,2240,1724,9,1728,828,707,21,29,33,25],[0x128c1ee6a92c5a0e62906208020a00398]),
(0x21e04198320e033807c3e07c3ffff000000000,[0x28023118923c100,0x1008608cf12c900,0x314440bc121c0e0,0x106320220359180,0x100f132c8819420,0x2920730c520bc00,0x399c19146d23d00,0x20c460bd112c8e0,0x31e03290520bc00,0x105070486b230c0,0x5b00a0c92880a20,0x20e4589c0e13c20,0x8c82a13a0359180,0x3164381c2d03c40],[8775,8771,46,38,22,832,14,1804,580,1684,6,2,300,2176,2048,9,1536,2068,703,49,1820,2188,320,65,1940,1824,69,2236,1852],[]),
(0x207840b832700a3861c31c63bffff000000000,[0x104b123d1239800,0x29060448cc0ac40,0x121e5898303c800,0xa04402cf11c0a0,0x414871c80b13020,0x80c53890f24860,0x8c122521eb0b000,0x104af240f232000,0x21e589829140e0,0x215061c82b130e0,0x388af244d20a000,0x649a872c6a224a0,0x408712c0e60c800,0x21e481c3134840,0x9a2481c5203d00,0x2a062248cc02c20],[8775,8771,46,38,18,14,684,12863,6,2,324,1676,696,2176,1804,21,69,1548,1688,2220,711,1568,2048,65,49,1820,956,61,9,53,1092,707],[0x108c9eb6a92c714e620d0208020a0020f,0x128c1ee6a92c5a0e62906208020c00358,0x12845ed7292c5a0c72906208020c00398,0xe9460f6b16a4a0e62906208011030107,0xf8ca0b6a92c719071040520c16838207]),
(0x213840d832b0093831c29c53bffff000000000,[0x1a2452184c0ac00,0x388911bcd209400,0x104a74447234000,0x104e8340712c800,0x20e4e419a260560,0x808f1c4ab118e0,0x20e4e419a759580,0x31223921c758980,0x190cd921c261560,0x116283c0d20bc00,0x31223921c060960,0x62c6a226466a1c0,0x6c86a241c861560,0x3222490c4c0ac00,0x104033c8af244c0,0x311051c80c12c20,0x4b4ca1c1c55a180,0x399e488c4e0a400,0x1910e919a760960],[8775,8771,46,38,14,556,12863,6,2,324,1676,320,2176,1548,17,1820,2048,1816,2092,49,1684,2220,1568,711,69,65,1804,1088,9,964,61,2204,1972,1696,1976,2068,21],[0x11941ee5a92c6a0e53106208020c00278,0x11849eb7292c694c83906208020c00398]),
(0x21b040f032e0087813c23c47bffff000000000,[0x188b123cd209c00,0x4082700cd22c080,0x46812c912c0c0,0x3082800cf22c480,0x395e09106e13420,0x2156361e4e434c0,0x18827048b034500,0x41604919a260d60,0x290c14480b13060,0x62e48734c92a880,0x2924d321c760d60,0x290cd921c260d60,0x31624921c358580,0x62caa24928699c0],[8775,8771,46,38,18,684,12863,10,6,2,452,1680,448,2176,1808,2048,49,1568,2220,1692,13,1552,703,1600,69,2232,1560,2100,836,1088,33,25],[0x10945ed5a92c720c520c4101c20c00271,0x108c9eb6a92c714c820c4101c20c00331,0x128c1ee6a92c5a0e62906208020e003d0,0xf9460d5a92c71d06290620802063820f,0x128c1ee6b16a4a0e6290620802103860f])]

set_option maxRecDepth 9999 in
private def da_18_9 : Ds := [
(0x20f0074333180ff843c1cc39978bc000000000,[0x80441bcf22c4c0,0x444e91a84c0ac00,0x33d120342551120,0x444d2030291a840,0x3c1121346461560,0x214411bd1234000,0x824879a2549140,0x19e304118158040,0x32027048492a880,0x1c4f21220058580,0x64f41a2549d40],[8775,12867,46,38,18,10,2,164,1280,428,692,1680,703,1544,33,2184,41,1692,2176,452,69,2236,1688,1568,1920,1304,704,188,1092,25,13],[]),
(0x21580738320e0ff829c3e07c18ec7000000000,[0x40023124eb230a0,0x28024388d244460,0x23d12195a649d40,0x10471240a6048e0,0x106120222761960,0x40d84595a148940,0x20d2651daf41640,0x1a2462144a0a400,0x5b2209220912820,0x645105b84a0a400,0x3120590c4f0b400,0x10404348a71c100],[8775,12867,46,38,14,548,1292,6,2,300,324,1676,17,703,1536,33,1696,2176,9,2212,41,1688,2204,69,1300,564,2196,2236,21,1724],[]),
(0x1860f40f032e008787fc23c47be1f0000000000,[0x188d02bd1209c00,0x221232984c0ac00,0x18927521f00c800,0x414e3310520c400,0x3124b2a1c788d80,0x2996361e4e44480,0x10c090ca06515e0,0x1054849e0f1c800,0x312408b90c2ace0,0x312237224c2ace0],[12867,22,18,824,1808,10,6,2,46,38,420,711,812,1280,1572,49,1552,1324,41,1568,16959,25,1948,1600,1336,1088,69,707,1860],[0x11941ee6b16a4a0e629062080210221b0]),
(0x18e0740b862700a3831c31cfc3f1f8000000000,[0x2142c1440641c60,0x1945109100348e0,0x4a96280dec0b400,0x19187699d28a0a0,0x8a0a04928599e0,0x2924638c510b800,0x88e4e415a621d80],[583,12867,50,42,38,292,1416,18,14,688,696,2,6,1804,21,9,1408,2080,1676,2072,320,703,1860,956,2096,53,33],[]),
(0x18e0f40f062e0087823c23cf83e1f0000000000,[0x18826048903bd00,0x10505180d23c080,0x298e8230510b800,0x8deb04a0249d40,0x2a07111e40204c0,0x10dc6080af22ce0,0x8d6851e0f04840,0x298ec221c290220],[12867,22,18,824,1808,10,6,2,50,42,38,420,8879,816,25,13,1700,1680,1976,1408,1828,45,1088,1456,711,1696,25159,1728,16959,2100,707,1860],[]),
(0x295819380e0e0ff829c31c439f0f8000000000,[0x20c2b13d072c8c0,0x3110f01d6128860,0x106120222749940,0x1912f415a158980,0x314871a0520ac00,0x39603890520bc00,0x2199259daf41460,0x141110482749940,0x29c811c4cc03c40,0x5b586921ea1a480,0x1998059da543c80,0x215a75bd121b0c0,0x3920530c4f0b400,0x311011c8ab03440,0x400440b0e91a8a0,0x106468a20a3a400,0x40aa089c689d20,0x5b586721e91a880],[12871,12867,14,6,2,38,292,8875,564,1676,560,1548,33,1280,1988,1324,1444,703,45,1076,1312,1688,41,17,1948,1556,1984,2100,9,53,12847],[]),
(0x204706d832b00ff86e029c53a4f27000000000,[0x1048f1c0f22a000,0x1a90e2258789960,0x19d653440942880,0x20d6761a324a140,0x19e452184a0a400,0x1918a59e4889920,0x221253440c3ac60,0x50f3164438c40,0x31da490c4a0a400,0x418811c8ec12c00,0x11ca30051223cc0],[8775,12867,46,38,14,548,1292,6,2,308,1664,556,17,2188,1548,703,2208,69,1304,1568,1956,1688,29,320,41,316,33,1604,49,2092,21],[]),
(0x207806b832700ff861c31c63a8f47000000000,[0x88912c0e644800,0x2157261da352120,0x380241250f2c460,0x21e4628c4a0a400,0x4aced530ae24460,0x11a2481c120bd00,0x8e6404722c480,0x4a86b249c569d80,0x2c926521ab1b080],[8775,12867,46,38,18,14,676,1292,684,6,2,324,1676,21,2176,1688,1548,69,703,2220,1308,2212,49,964,41,53,9,33,707,61,2092],[]),
(0x18f00743c31803981cc43c87978bc000000000,[0x21f13094509120,0x10208184f1248a0,0x21a0f3818228d60,0x1a427a0a90a880,0x3c0cd2b88260d60,0x2146613cf004820,0x1a24589c0e13420,0x3c0d2238a360960,0x214d093ce060560,0x444f212861681c0],[12871,12867,18,10,2,54,46,684,1552,38,164,436,711,1280,25,33,29,1800,13,196,21,1564,5,700,704,41,1560],[]),
(0x21b006f032e00ff813c23c47a1f0f000000000,[0x214e33480a12420,0x188b1240d20a000,0x2250e2a96661da0,0x291484b4d259d80,0x299a05212c22ce0,0x3082800cf22c480,0x188b1248c809c00,0x3122b9152350980],[8775,12867,46,38,18,676,1296,10,6,2,452,684,1680,21,2176,1696,41,703,1552,2212,1308,25,1088,948,707,49,444,13,61,33],[]),
(0x287818b80e700ff861c51c8398ec7000000000,[0x2023124d12c080,0x1048f2c4c83c800,0x20d275198d2c960,0x2a4ed2287262160,0x290c21c8ed0ac00,0x11e037a0d20c400,0x1ad4649dae2b080,0x2ad4649dac24860,0x290725a1a649d40,0xa447a0d03c420,0xa1e5898f204040,0x1a2381c4f0b900],[12871,12867,18,14,692,1676,6,2,38,676,8875,688,21,1548,1292,61,1312,1964,703,1688,41,1972,45,316,2084,1988,2204,1984,1968,812,1728,2212],[]),
(0x187806b8c270063831c61cc3a8f47000000000,[0x58ca9611b2519c0,0x2146b7354864920,0x400430b4f1240a0,0x41c24100b134860,0x11a237a0f20c000,0x118e30050f248a0],[12871,12867,18,14,688,1548,6,2,54,38,676,21,1292,692,8891,1804,684,46,9,703,1560,25,2176,49,324,1824,1308,2228,57,41,1964],[]),
(0x287818b8c270063821c51c83bffff000000000,[0x88af244c83c800,0x409c6004702c480,0x31c450ad1223c60,0x215a7719881c960,0x11e047a03234400,0x215b219dc65a180,0x1b4e85b8c92b080,0x88c4048ef1c0a0,0x28d7222187719a0,0x419c0688921c0a0,0x20c120ad072b0c0,0x924898f00bd00,0x2924638c4c0ac00],[12871,12867,18,14,688,1548,6,2,38,696,703,1804,1092,1964,1432,21,820,1824,2204,53,1076,2104,1728,1968,828,940,9,2224,2232,1836,69,1348],[]),
(0x1980f06f0c2e0047823c7c0f821f0f000000000,[0x21a205212d3b8a0,0x299b121dc848140,0x18448380b223cc0,0x2992e5225121da0,0x10106184b03c880],[711,54,46,38,22,18,820,16959,1808,10,6,2,1536,428,804,25,1324,1296,1836,41,49,13,57,1588,1572,956,2104,707,1088,2208,2204],[]),
(0x28873047c1700a384006e0bc3ffff000000000,[0x221a728c5109800,0x888c2bdb232000,0x1140d448e309880,0x41a00888722bc80,0x35073148310401,0x28e4d819c8244e0,0x29c4e0c1a824860,0x320811bcb214400,0x2a062248f004420,0x19686bcec12420],[311,12871,820,2108,38,1332,18,14,16567,2200,6,2,1472,2060,1920,711,49,1676,21,45,29,9],[0x128c1ee6b16a4a0e62906208021202278]),
(0x280f3143c31803980c02f0f83ffff000000000,[0x398a3234510a000,0x29cd24403119040,0x80ad2306f34900,0x6a0e61b0520b800,0x80451bd1232c80,0x3a0ad238311c840,0x321e70c40c2c880,0x2906814412340e0,0x6a1661306e0a400,0x38e22440ce2c880,0x6a1670382c12460,0x41cc51003223460,0x21a0d2a4713bc40,0x21ded2a43134000,0x11d661a4306b800,0x292473411113c60,0x11d6648c2e041a0,0x21a0d2a4f11bc40],[439,12871,38,18,10,2,448,188,13,16695,948,2056,820,1820,711,2076,1920,2192,1568,836,25,1944,1560,1416,1408,5,45,29],[])]

set_option maxRecDepth 9999 in
private def da_18_10 : Ds := [
(0x42274887a08f08003fc6e0bc3ffd8000000000,[0x3a1c23103100ca0,0x28c4e090f232000,0x1102700e45321c0,0x31051040e543860,0x41e00798b224460,0x3b9022900333c20,0x41e02894d21bc80,0x220e21c8d10bc00,0x21620798703c900,0x82451390b1b080,0x39073148310401,0x1962181d0f228c0,0x2a0801c8cf0c040,0x199e0894f022900,0x20e51299e280500,0x41627805e624860],[315,12871,568,14,1696,6,2,304,300,2188,9,711,1536,2060,2220,2096,1336,1076,2224],[0x128c1ee6b16a4a0e628c4408021404463,0x128be0e6ad8a4a0c728c44080214044a3,0x1283e2e6a58a5a0c538c44080214044c3]),
(0x28633113c25806982003b0ce3ffff000000000,[0x98801891229da0,0x1962d3b89244040,0x35073148310401,0x14d21206121da0,0x1a20d3b8d2144a0,0x306083807213ca0,0x6958642c8e0a400,0x4189200ca13b440,0x221ed3b0d20c400,0x39208344b213c60,0x43460130ae0a480,0x11676bca90b0c0],[311,12871,820,1432,564,436,10,703,38,1092,2,1332,176,2056,1936,2184,964,5,1552,1944,188,1920,1804],[0x128c1ee6b16a4a0e6290620802160225c]),
(0x42634893a0a708003fc6b0b63ff9c000000000,[0x1a1cf240e611620,0x1a1d231420110e0,0x7186c1249009400,0x221d21186709400,0x1b9061148f09c00,0x4162079872140e0,0x10451c9060b8e0,0x41e00790512c860,0x7112732cac0a800,0x206259004c1ad00,0x912b31d92015c0,0x40ca6148900bc00,0x1a0e0148b123c20,0x305c8048e913060,0x912732cb2031c0,0x1a24479a3039440,0x10d0e2a8103bcc0,0x11d0e1a83133c00,0x23825028cc1ac40,0x1a0a11481033ce0],[315,12871,440,10,1696,2,176,172,2184,5,711,1832,2224,1964,2204,1336,2068,13,1076,2096,1956],[0x11941ee6b169520e62906208021404433,0x128c1ee6b16a4a0e629062080218044a3,0xf84a2e6a54c5a0c439462080214044c3]),
(0x29703113c25806982003b047bffff000000000,[0x39a241bc520c000,0x46713d11248c0,0x4e81b4a614880,0x4102602c6c6c8a0,0x35073148310401,0x10c32320a021da0,0x39a250c00f14860,0x80ed1b05144880,0x188ed0b8922c500,0x18a4d3b891440a0,0x219876bd0b0a400,0x299c76c1091ac40,0x8242244ac3bc60,0x68d854088e0a400,0x6a02502c6c224c0,0x415876c80e22c20,0x414c32382b6c840],[311,12871,820,1432,436,10,703,180,2,38,196,1332,16567,2056,1920,45,964,2184,5,2176,1536,1468,704,2072,21,1472,33],[]),
(0x42784887a08f08003fc6e0bc3ff87000000000,[0x7158430c500a400,0x31483088123b900,0x200d27204708ca0,0x39073148310401,0x41e0178872244a0,0x299ee424f01c880,0x221c628c4f09c00,0x3a235982a130e0,0x3a060244b20bc40,0x190ae428103bcc0],[315,12871,2116,1076,1336,18,14,700,6,2,2060,2176,1696,711,9,1536,2204,49],[0x128c1ee6b16a4a0e62906208021a044b8]),
(0x42d848b8a0f108003fc61ca3bff27000000000,[0x7122628c4c0ac00,0x8863a1c12c860,0x1b9122848011cc0,0x7120530c4c0a400,0x711e538c4b0a400,0x2152161c7272cc0,0x40827018b224060,0x71d805986a2a480,0x31068748a913020,0x4082601cb223c60,0x21962495cc1c8e0,0x21d80599d22a460,0x715225986c228e0,0x408060c8903c4a0,0x71d814946a22cc0,0x40827014d224460],[315,12871,312,6,2,1696,320,316,14,2176,711,17,2224,2048,45,37,1920,49,9],[0x1093e2e6a58b520c52040311c21404439,0x107ca2e6a54b620c42840311c21404459,0x107c64e6a92b620862840311c21404499]),
(0x2833303cc1e0087840070ce63ffff000000000,[0x3a1b230c22010a0,0x40e020c41233ce0,0x188a62442c448e0,0x302253851014860,0x188c03bcb20c500,0x290ed32c6e04820,0x80a72404b448c0,0x35073148310401,0x41de60c4121c040,0x40e023bcd204420],[311,12871,180,2,948,26,703,436,10,38,18,2048,16567,1332,1604,2184,1468,1928,1856,61,2072,29,696,65,2200,1092],[]),
(0x84730d8c2b0053809c49cdc3ffff000000000,[0x88901bd1229c00,0x3a0d1015a218480,0x2218569a321b8e0,0x21dc0695911a0c0,0x95070089034860,0x21a203b8ac1b500,0x21dc56c4cc44860,0x3a0510b4a61c880,0x1a1856c4c93b880,0x391e628c510b000,0x244d21a187715a0,0x104032c8ef240c0,0x4120628c510b800,0x6c46a2264871d80,0x6c46a24927621c0,0x20cee899256a180,0x1904d044d2414e0,0x88eb299e800e40],[8775,12867,38,14,6,2,300,1408,560,1548,568,2188,69,703,1816,1948,1824,1076,17,2204,1432,816,53,1460,2240,2080,1804,1856,29,1860,33,1596],[0xc941ee8b56a4a0e6290620801f422198]),
(0x87830b8c270063811c51cc3bffff000000000,[0x104af240f232000,0x20450b8f124060,0x1c2312092344a0,0x3a0450b4d118080,0x104b023d1231c00,0x1a0803942d34840,0x121e5898303c800,0x6b8eb430912a460,0x11e038990f0c800,0x32023048e2240a0,0x6c86a2c567621c0,0x2164e3a182199a0,0x6c9885b8891a8a0,0x88712bd063c800,0x6c967730aa22460,0x29c821c90d03020,0x414821c8ed03820],[8775,12867,38,18,14,684,1420,6,2,688,696,1548,2176,703,1824,69,324,1432,21,1564,1968,1804,948,53,1964,61,2104,9,65,12863],[]),
(0x28ac3078c3c000f800c61ca9bffff000000000,[0xa1e72407214400,0x408a30b404348e0,0x3882d02c922c060,0x2180d0b0511c8a0,0x1898722ccf2c9a0,0x41a043c4520b800,0x40da0204a7148c0,0x299681b8526b0e0,0xa1e61447224000,0x310e51203203460,0x29d881b88b349a0,0x299643b0521b9a0,0x118670b4082c880,0x9206144f203d00,0x699643b0491b8a0,0x81033bcd024840,0x3200d0b8522c4e0,0x11de81c08b0c800,0x695063b04e22460,0x69d882a4ce22c60,0x6950232c891b8e0,0x699682a4ee1b040,0x21e61447022420],[439,12871,308,1416,38,2,196,1076,16695,564,707,1936,2208,836,444,1552,960,13,2080,1332,2192,1824,432,21,2076,1920,684,1856,572,1928,2180,1932],[0x128c1ee6b16a4a0e62906208022002334]),
(0x28b83078c330033801c61ca3bffff000000000,[0x104911bd0534800,0x2344b338a81c8e0,0x121f201e2509a00,0x9a1201627121e0,0x41c801c0ae0c840,0x30de7290520b000,0x121e7340b20c400,0x8870244f241800,0x695c85988c1a4e0,0x215c63b1121ada0,0x1b42b338a821d80,0x8247119112bc80,0x8804448713c0c0,0x69d865a06e2a480,0x6906861e4b2b8c0,0x118070c91123c60,0x120040c8d12c060],[567,12871,38,14,556,1420,6,2,568,820,707,560,1560,2080,1076,16823,17,1940,1824,684,1860,1924,2076,2208,960,1548,1820,53,316,1944,828,21,1604,29],[0x128c1ee6b16a4a0e62906208021c022d8,0x128be0c6b96a498a83906208021c02338,0x128c1ee6b16a4a0e62906208021e02358]),
(0x29983078c3c000f801c61c33bffff000000000,[0x31e242a02e13400,0x305a0408e42c860,0x11e240a0d22c000,0x1902d1311233ca0,0x39a03414520b800,0x41cd22ac4d1b880,0x2922730c520b000,0x104a834072044e0,0x391c040cad32c20,0x68dc43b1092acc0,0x90dc4430e569960,0x695663b1091b880,0x68dc42acc93b100],[567,12871,16823,38,30,22,14,6,2,1088,572,2196,1820,1932,33,2076,1548,711,1968,1068,1420,17,1436,61,1604,1332],[]),
(0x287830b8c270063801c51cc3bffff000000000,[0x2190b381a228460,0x290f230c4d0a000,0x104912bd063c800,0x11e047a03234400,0x28cc0220f20b440,0x104af244c83c800,0x11a247a030048e0,0x388230490f2c480,0x11e04898120bd00,0x104b0244c744800,0x19c3203448214c0,0x35073148310401,0x21e381cc90c440,0x20cc72c80b13500,0x191206950c3acc0,0x120040c8d12c060],[567,12871,820,38,18,14,6,2,684,1432,696,688,1804,21,1548,707,16823,1944,69,1076,1468,1420,948,53,1968,1856,49,2072,65,1924,57,324,1332,1964,45,9],[0x108c9ee6a56a620c53906208021c022d8,0x108be496b96a619053906208021c02358,0x107c6496adca618a83906208021c02398]),
(0x29b030f0c2e0047803c43c27bffff000000000,[0x188b123cd209c00,0x188af444e60c800,0x21dc359a4c2b500,0x414e62384d0ac00,0x3882800cd22bc80,0x10c060c8af440e0,0x6b10772cc92a880,0x416079102e12c60,0x299636c90e230e0,0x316209104e1b020,0x10c050c88f3c100,0x39503310520b400,0x3082800cf22c480,0x398a32480d13020,0x2924c41dc3599a0,0x41ca32480d12c20,0x320822c80d1b820,0x29961620f26b880,0x18825048d024500,0x2924b32183689c0,0x395e89102c1ac40,0x8af240eb1a020,0x6a186581c921ca0,0x4082700cd22c080,0x184d03c90411400,0x10c270488f2c4c0,0x291013c80d12c60],[12871,12867,18,10,6,2,38,688,1552,684,703,696,1808,1424,21,1824,1948,944,1860,1816,49,824,53,1964,1968,1068,1856,29,2176,61,956,695,25,1588,1348,33],[0xf846496ad8a718a720c4102021c02271,0xf9460c6ad2a718e520c4102021c022b1,0xf9422b6b12a71cc520c4102021c02331,0x128c1ee6b16a4a0e629062080222023d0]),
(0x507830b8c270043811c41cffbffff000000000,[0x396261904d0a000,0x88b1240e604900,0x300b023d070b040,0x2142e134c71c900,0x290c138c1243040,0x2a186689c724860,0x121e5898303c800,0x315e81904c09c00,0x31c450b11223c60,0x41603310520b800,0x2904c0b4c83c860,0x1e037a0d112420,0x395e3310520b000,0x100233a092344a0,0x214c21c90e03020,0x38825048cf24460,0x3a060244ad0c840,0x2924638c4d0b000,0x194123b848234c0,0x120040c8f11c0a0,0x4122538c4d0a400,0x21dc26986c424a0],[12871,12867,18,14,6,2,42,38,711,944,828,1692,2228,1560,832,956,2104,25,49,2080,57,1092,21,1824,61,320,65,9,707,53],[])]

set_option maxRecDepth 9999 in
private def da_18_11 : Ds := [
(0x423c4833a01f08003fc7c0e63ffc3000000000,[0x398ae2444f0a000,0x288e0184d2221c0,0x30ce10150e14880,0x1b90511c9009800,0x41c66144920c000,0x810e3ac72244a0,0x709630242c2a880,0x188280408c3c8c0,0x2906e12cd20a400,0x80862c47242ce0,0x41ca6244520bc00,0x10d487408c324e0,0x5487448b3b0c0],[315,12871,952,26,1696,18,700,10,2,448,2200,1544,13,2056,711,1076,21,1944,2076,5],[]),
(0x42554833a01f08003fc7c0e63ffaa000000000,[0x1b90609c9111400,0x2b90321c4f09800,0x39464080d2121c0,0x39101138a61c800,0x1b90511c9009800,0x41a222c02f3c860,0x218a71841213900,0x41a241bc323c0a0,0x40de22c091348e0,0x3120513c723a500,0x52512cd2231c0,0x41c822c02f34860,0x523230d212dc0,0x3a0441bc32340a0,0x963230a974820,0x950e3ac5224400,0x95841ac5172800,0x3a0261bc11248a0,0x39a222c02f42860,0x39a241bc30428a0,0x7014412cc90b0a0,0x70142230cb0a460,0x71185028291ac40,0x700a1230cb1a840,0x2190e3a43213c00],[315,12871,952,1696,2204,832,9,711,1948,1,2072,2196,1076,1940,1336,1944,5,2080,2060],[0x128c1ee6b16a4a0e62906208022404469]),
(0x425c4833a01f08003fc7c0e63ffa3000000000,[0x394ce2444f0a000,0x2b90321c4f09800,0x384b220866021c0,0x941210c87438c0,0x3a0040bc722c4c0,0x19d20121d234080,0x2922e42cef0c800,0x1b90511c9009800,0x30de2240a9448e0,0x70121230cb1a840,0x188070c0b233100,0x7118512c6a0a400,0x3120e424f213c60,0x3960e4287133c40,0x39a2e428302bc00,0x119851a83072400],[315,12871,952,1696,10,448,2,176,2204,13,2056,711,1948,2176,1076,1408,5,1336,2076],[]),
(0x42c34833a01f08003fc7c0e63ff3c000000000,[0x1b907110d109400,0x946e410c714800,0x1b9051189009c00,0x10c922c0283c4c0,0x214080c4d21ac40,0x416041bc523c4c0,0x46412cf22b1c0,0x290e132c5273c00,0x39073148310401,0x41e261bc502c880,0x41e262c0921bc40,0x31c28040b21a440],[315,12871,1076,1336,26,960,18,10,2,700,2192,1696,29,1936,2072,2056,711,1536,1544,1084],[]),
(0x425c4833a1e108003fc43ce63ffa3000000000,[0x394c82444e0b000,0x1a1d22904709800,0x1b9051189009c00,0xb91200ce629040,0x21c6088e323ca0,0x40a2408c0f2c8e0,0x39073148310401,0x290060b07272ce0,0x41de51c4520c000,0x41de60c0121c440,0x29d687448c0a800,0x82422bccb44460,0x31d287408c1a840,0x18a4e424af240c0,0x29c2c049c8244c0,0x824e42ccf244a0,0x70d66208aa0a400,0x70183204ab328e0],[315,12871,1076,1336,10,448,2,188,2176,13,1696,1928,2056,711,25,2076,2096],[]),
(0x42a3486ca0a708003fc6b0c9bff5c000000000,[0x188f12b900204c0,0x1a1d22904709800,0x390701390609400,0x180f2218222a1c0,0x39073148310401,0x1962e42c8f148c0,0x48e424722c0e0,0x10cee42c122bcc0,0x199ee42cf12c840,0x3960e424920bc00,0x715873248b0a800,0x714671248b0a800,0x1d88740c90a880],[315,12871,1076,1336,10,444,2,192,2184,5,1696,1536,2064,2048,711,1552,1084],[0x128c1ee6b16a4a0e6290620802260449c]),
(0x2087864731700ff85e051ca3b71b8000000000,[0x28e4b41e2180880,0x2153019e2258580,0x2158859a121c4e0,0x1054849df233400,0x215071ac510c000,0x21431140d241c60,0x290723c5865a200,0x32123794520c400,0x20cae3c56662200],[8775,46,8883,38,18,14,684,708,6,2,1664,292,1324,9,1548,707,1280,49,2080,1692,1304,41,2188,308,21,711],[]),
(0x288798470d700ff85e06e09c28f47000000000,[0x290500c4e644860,0x2c4f21914682120,0x380440a4cd2ac60,0x1c4ee2920851920,0x105a559a4f3b000,0x291001c8f114020,0x10104098ef1c8a0,0x19d862144a0a400,0x1018859ded0c8c0,0x1002b33643611e0,0x8923bcab09900],[12871,12847,940,18,14,6,2,38,676,1988,1292,703,304,1536,2100,836,1664,29,1560,9,45,41,1444,1692,816,1084,1324,21,8875,1856],[]),
(0x40878e4761700bc051c51cdc371b8000000000,[0x525c658c4d0b000,0x1016851df20b8c0,0x314871a0520c400,0x41c3010e46200a0,0x782491054672160,0x19e228150c23640],[8775,50,8887,42,38,18,14,688,708,6,2,292,1792,9,1456,21,1092,2188,1820,1676,2212,45,1408,2080,69,703,2200,25,2236,2208,836,1704,711],[]),
(0xc1708ef0601e04787c07c087a1f0f000000000,[0x315405a12e3bc80,0x100e418511348a0,0x79dd22196552120,0x238eb31532521e0,0x8d876a23014800,0x8992021a481860],[12871,22,18,824,1808,10,6,2,50,432,8887,42,38,804,25,1456,1424,13,45,707,1664,1700,2204,53,1080,1840,1476,1856,1952],[]),
(0x107840b81e700a387fc61c6398ec7000000000,[0x104b123d1239800,0x20450a4d01c480,0x5a8ad241d262120,0x52d2c434b124060,0x20e492a1c251d60,0x41844080b23c060,0x2924a621c648d60,0x4aa435a1d0244a0,0x11c040a0b234460],[8775,8771,42,38,18,14,676,1476,6,2,320,1804,688,21,1548,2176,69,1420,703,2212,1440,45,61,1820,1944,1976,57,29,1088],[]),
(0x113840d81eb009387fc31c5394ea7000000000,[0x104911bcc5048e0,0x5b0d02350353920,0x4ac8d1c1d252180,0x4c06d4458158140,0x5a92c3391124860,0x1924c321c549d60,0x16237a030148e0,0x4a8911c1cc5a240,0x4ef342458a040],[8775,8771,42,38,14,548,1476,704,1804,6,2,324,17,1548,2212,2176,703,1420,1440,2048,1820,568,9,65,1816,25,1940,45,700,33,2068],[]),
(0x11b040f01ee008787fc13c4791e8f000000000,[0x2155249d6672180,0x4082700cd22c080,0x5251163a05591a0,0x4a8912c8cc72160,0x188d02bd1209c00,0x4a8ad24586581c0,0x3082800cf22c480,0x395e09106e13020,0x104af248063a060],[8775,8771,42,38,18,676,1476,952,1808,10,6,2,452,21,2212,1552,2176,45,703,1424,2048,1472,1920,2080,1852,1816,1072,1948,25,33],[]),
(0x87860b84e700a3811c7fcc398ec7000000000,[0x104b123d1239800,0x1913251d6d720a0,0x1c2312092344a0,0x291ca1a16069d20,0x291474b9121ada0,0x11a2381d120bc00,0x1048f2c0f232000,0x215875a1c91a9a0],[8775,12867,38,18,14,676,1420,684,6,2,696,1804,21,1348,2176,1292,69,703,2228,324,1820,2080,2084,2208,2092,53,2212,57],[]),
(0xa7860b84e700a3811c7fcc398e87000000000,[0x1caf1c4c80b440,0x88af244c8048e0,0x48da652d0c2b880,0x28db2519c922160,0x394861a0520b400,0x30904080702c8e0,0x2150b1b92051da0,0x191466ad0e4c8a0,0x41c440b4d22c460],[12871,12867,18,14,696,1804,6,2,684,703,680,1292,21,1432,804,2208,1468,1420,1976,1088,2216,1692,37,2092,2228,679,1596,53,2116,41],[]),
(0x287860b84e700a3801c7fcc398ec7000000000,[0x104b1240f241800,0x20d062b42a024e0,0x20da27224a3a4a0,0x68d474b90b230a0,0x3150119052034e0,0x28cf24104603420,0x285a0189043c8c0,0x21e3898f00c840,0x102458983043ce0],[567,12871,820,38,1348,18,14,676,6,2,696,1944,21,1804,16823,1820,1292,41,2072,948,2092,1420,2080,707,57,1092,45,316],[]),
(0x29b060f04ee0087803c7fc2791e8f000000000,[0x221c051d2b334a0,0x290c2448e91a820,0x235474accc2b900,0x215275390b6c8c0,0x1c251891223cc0,0x221c06acca2a4e0,0x219606b9092a8e0,0x4082700cd22c080,0x3082800cf22c480],[12871,12867,18,10,6,2,38,676,8875,696,1808,684,1424,21,1296,41,2212,703,1436,956,836,33,1088,53,25,1604],[])]

set_option maxRecDepth 9999 in
private def da_18_12 : Ds := [
(0x487860b87270083811c31c43bffff000000000,[0x396261904d0a000,0x104af240f232000,0x194883ac2d33800,0x2144b0b90734860,0x2390928da759980,0x314871a0520ac00,0x2b9121918659da0,0x986404901c4a0,0x22cf21b0cd2a1c0,0x20d062b82c3ac00,0x46f244c881c40,0x21e481c3134840,0x40025308921c0e0],[12871,12867,18,14,6,2,38,688,711,1088,1976,1568,1820,948,21,1548,1432,2096,33,2072,2092,45,1072,49,53,1852],[]),
(0x1207819074e700ff821c3e07c18ec7000000000,[0x2902d1411219cc0,0x214724412651da0,0x4b510538ab1b080,0x4242a0362359580,0x10505048cb23060,0x20430b4eb33080,0x1058759a3243c00,0x8b10f5c80a0a440,0x5a22460c4a0a400],[12871,12855,964,18,14,6,2,46,1588,300,38,676,707,1536,33,1292,2076,1984,1708,1092,49,41,2212,21,828,9,53,1344,1688],[]),
(0x42274907a10f00c079c5e07c3ffd8000000000,[0x391c530c510a000,0x114871b912004c0,0x9c03710c2448a0,0x100c708dc42c900,0x288123850470cc0,0x20ca83481013ce0,0x298821b90704020,0x190ed33e4889600,0x190c23c8b104020,0x22202894cf3c860,0x19a5129de280480,0x39073148310401,0x1c10d31247895e0,0x19628809f221cc0,0x316208206f3a880,0x700480a8cb3a4a0,0x190cd2c64881de0,0x190c23c8b00c500],[443,12871,14,564,1676,6,2,304,300,292,9,1536,1408,2204,824,2200,711,2072,1336,1964],[]),
(0x42a34913a12700607cc5b0763ff5c000000000,[0x22022044ee1acc0,0x1880f0c4b231100,0x280241b85241cc0,0x8dc2218e82c800,0x1963231de811200,0x400263906e2c840,0x10d0d34247895e0,0x196274408f148c0,0x10ccd2c648811e0,0xba4c2ace402120,0x10cc14488f3c400,0x18907348b123c20,0x71d666148a0a400,0x71125620eb0a800,0x2218758dd204420,0x10d05348ef0c480,0x19a5041627105e0],[443,12871,10,436,1672,2,176,172,164,1536,2192,1408,5,824,1212,711,560,1180,1940,704,1424,1964,1604,2200,1336,2068,29],[0x128c1ee6b16a4a0e62906208022804523]),
(0x43834943a187018073c4f05e3fe7c000000000,[0x8a81b8813c8c0,0x115c0190283bcc0,0x992359dcc04900,0x388c01a02e2c880,0x31068114f20c400,0x2146d14a2178200,0x408d200c812b8e0,0x2904d1ca08899e0,0x2146d149e888600,0x54259ccc72500,0x40c92338a700820,0x292477c10d1c440,0x29246844ed1bc40,0x705434980c42ce0,0x2484d195e781a20,0x2146d14a2881de0],[443,12871,12867,440,10,1684,2,172,164,1408,1680,176,1928,1152,18,2184,5,49,703,2056,45,37,1180,1432,708,692,2200,1800,13,1440],[]),
(0x423c4833a01f06004fc7c0e63ffc3000000000,[0x80a62444e3ad00,0x8dc629c0244880,0x1dd22190518820,0x2142703c6b34900,0x398401c4b00c900,0x189002902e3c8c0,0x392003146f44840,0x7118512c6a0a400,0x10c2502512231c0,0x8c8ea32e00685e0],[443,12871,26,948,1688,18,700,684,10,2,2056,2176,1544,1408,1336,1936,1424,711,1080,2240,2208,5,21,1200],[]),
(0x435448cca07900187f070c99bfeab000000000,[0x38cc11448e2ac00,0x105c031ca444860,0x3980e0acaf14860,0x41422200f01c8c0,0x30864414123b820,0x385c01a0c4148a0,0x39073148310401,0x2902e030d21c040,0x19c0e0acb234440,0x4182e024af14880,0x7198722ca91a840,0x3204023ca90b8e0,0x12220a0b23c060,0x119881a4b222dc0,0x28cd221c4e0a000,0x321643a46a13dc0,0x709461a4eb23100,0x1388742caa32460,0x709441a4ac42cc0,0x1198722ca91c9c0],[443,12871,2,180,1664,1088,956,708,2204,37,1944,1552,1436,2068,1544,1336,2064,1432,812,2080,1556,9,711,432,1948,576,33,452,13],[0x128c1ee6b16a4a0e62906208022a045a4]),
(0x434c48c3a01f018073c7c09e3feb3000000000,[0x50b144c4395c0,0x291123446f01c20,0x119c4194013c900,0x20a60b8871c840,0x188ae22430448c0,0x10d0031cb20b880,0x205e3281113c8c0,0x39073148310401,0x40cae2243234040,0x290c23c02f1c900,0x9c8e2ac5234400,0x121871a83072400,0x29107344520bc00],[443,12871,18,692,1680,10,448,432,2,196,2176,2056,1408,1336,2236,1160,711,1432,5,1544,1088],[]),
(0x42d848b8a0f100387e061ca3bff27000000000,[0x1902513808348e0,0x21d09281c1188c0,0x2196861c692c9c0,0x40447014d21c480,0x2190c381c2184a0,0x80e44087233ca0,0x394cb401c118880,0x824f121a381220,0x398921944e0a000,0x2152861c6b748c0,0x1024d4062679200,0x21528599d23b060,0x102500a1a6895e0,0x715285986a3b080,0x71d88598722a480,0x1010d0ca0589de0,0x890d04a0579220,0x824f121a489a00,0x820793ccd14500,0x10031921a779a00],[571,12871,14,548,1164,6,2,308,1664,560,556,1548,1952,1420,2080,1092,2196,37,1180,1824,17,1176,2208,707,1212,324,1436,9,45,1216,29],[]),
(0x43074887a08f01c071c6e0bc3fef8000000000,[0x95c3010e2448c0,0x29e008a07233c80,0x3a0450809233860,0x88e28503348e0,0x8112395c3110c0,0x2904f0c0e644860,0x39073148310401,0x20d0d2c64779a00,0x1949281da68a1e0,0x28db2219e088600,0x28c92799a881e20,0x5437090b3a4c0],[571,12871,18,14,692,1676,6,2,292,1152,304,300,1536,1408,9,12867,1952,2204,1088,1336,45,2220,964,1464,2096,703,37,816,57,1460,1204,9015],[]),
(0x435848b8a0f100387e061ca3bfea7000000000,[0x29c801c4ce12c20,0x21c261381228d00,0x8a1201da68a1e0,0x41c320384430ca0,0xa005118f01c880,0x418821c0f20a400,0x380432849234500,0x2190c381c2184a0,0x1953271d8622160,0x20e4b3152270580,0x2922690c4c0ac00,0x1b80c42cc721520,0x8bcb03b44b0a800,0x2384c3a4a834860,0x19a4723849430a0,0xa320a1a581de0],[571,12871,14,6,2,560,556,308,548,1664,1548,1420,1948,2204,1164,9,20923,2080,69,2072,1600,2196,65,1468,1336,61,2224,964,1212,17,711,1176,1088,21],[0x128c1ee6b16a4a0e62906208022c04598]),
(0x43e04998a0f100387e061c33bfe1f000000000,[0x20ce2444cb0b800,0x22025138063c860,0x398120b84428d00,0x391e540c520ac00,0x2920730c520b000,0x40404388b21bcc0,0x298e020c4e0c900,0x104c72bc9204100,0x20c4e0b111348a0,0x848b13340c0a440,0x39073148310401,0x7c8f04340b12420],[571,12871,30,22,14,6,2,832,1084,308,580,1664,2188,1436,2068,1556,45,1948,49,2096,1964,1548,711,37,1180,1336],[]),
(0x510748878c8f01c071c3e0bc371b8000000000,[0x888e280e334900,0x3248e1a8510c000,0xa90b125c664800,0x390c828c520c400,0x7092051d860c960,0x291b219e00899e0,0x92851c3232dc0,0x1a220798b0248e0],[571,12871,38,18,14,692,1676,6,2,292,304,1536,300,9,1408,21,1280,703,41,2080,2200,708,45,2072,1592,2204,20923,2084],[]),
(0x22b088723310f0007c19cbc3ffd4000000000,[0x388260447242c80,0x29824040f243c60,0x41e021c4ac248c0,0x31623140ef44880,0x1b912224500b000,0x194060c0e944880,0x20e253c04c34900,0x2bd12324500b400,0x111e3338b204420,0x416233c04d248c0,0x811ae40e2691580,0x95c61bc9212400,0x15c61bc8a12420,0x41e122346c2c4c0,0x3164243c9003420,0x416233c04d228c0,0x20e45720100b040,0x7824a0892571960,0x95c70486f22440,0x8de7048ae32440,0x21e021c4aa33100,0x29a4243c8d0c000,0x95c80486f22440,0x3164243c6d0c000,0x3164043c7013420,0x92170391a060620,0x20a071c4aa438c0],[8775,8771,2,172,1408,164,1152,188,184,703,1568,1092,5,1944,1808,1692,1172,2184,1792,2060,69,940,65,1856,1920,1416,2068,2108,700,1164,2072,2204,2236,17,1800,836,1688,316,1940,576,1344],[0x128c1ee6b16a4a0e6290620802300052c,0x128c1ee6b16a4a0e62906208023200534,0x128c1cf6356a4a0e4198a20802320054c]),
(0x2d4083c22990d8013c2cce1bff2b000000000,[0x448344ee2c860,0x80722c0913a0c0,0xa1c71c05134800,0x18a262b9120ac00,0x2922743c720b400,0x11dc8310120a460,0x9e262c07203d00,0x3920543cd203420,0x119671a4ac93880,0x9a22438b004860,0x8e05344ee44800,0x40cc1144922b000,0x2d3040041891e1,0x7c8f1240ad0a400,0x46513d123b880,0x7c8b0244eb03420,0x7920b3952068640,0x41e262c0720b400,0x824733c502b880,0x9dc4048d013c60,0x399e8240aa0a400,0x1e2443c720c0a0],[8775,8771,2,196,1180,960,1428,700,184,1920,699,1696,1560,1792,2188,1680,1800,2048,5,1588,2072,1692,1168,57,1816,2176,1416,428,292,1176,69,2208,1684,1420,13,1544,572,1548,1948,1092,9],[0x128c1ee6b16a4a0e62906208022e004e8])]

set_option maxRecDepth 9999 in
private def da_18_13 : Ds := [
(0x2d4080f22990c181f02ccf83ff2b000000000,[0x3a0060c0522b480,0x28c040b91234440,0x299033b81024840,0x21dc814072324a0,0x46413d122ace0,0x321c71c052230a0,0x2a1e60c012244e0,0x7118f3152290e00,0x4f22444543c60,0x391a5919e90c000,0x30a033b912224a0,0x10d25938ec22cc0,0x29e2443c700a800,0x28de8244f20b800,0x30a03438ec2c880,0x9e2443c722b400,0x321c71c04c2a880,0x29dc8248d01bc40,0x314f24383019040,0x2924733c500b800,0x292427982e040e0,0x9e220490d1bca0,0x3924533c700a400,0x21dc12c84f1c0c0,0x29dc1248501bcc0,0x30a033b909228a0,0x219e82c8ee04020],[8775,8771,2,196,1408,172,188,1180,948,699,1664,2232,1816,57,1568,1920,1812,2188,5,1088,1976,1936,1416,2176,1420,2080,452,2196,2076,832,1560,2116,1948,1804,21,700,1168,576,1548,1336],[0x128c1ee6b16a4a0e629062080234004e1,0xe7c6505a92d608e8310a3080230004e8]),
(0x323089323c10c601cc07cb63fedc000000000,[0x188a444412340e0,0x18825040f243cc0,0x206203bcd212c60,0x2a023040f2124c0,0x322253c08c14860,0x2a1d2324900b000,0x20dc233cb20c400,0x7822920543589c0,0x786292024370960,0x19c112c8c810480,0x31e042c5121b040,0x19e04444b233440,0x10ce624031448a0,0x30dc890831040a0,0x19de5148910b400,0x18a4433cf004420,0x18a4443cd00b400],[8775,8771,10,452,2,1152,172,188,184,1408,1928,5,1436,1816,1672,699,2080,57,1812,1568,1088,2056,1424,1556,2184,1920,13,964,572,1184,2232,1172,703,836,2104,1344,2108],[]),
(0x32c088723310f0007c19cbc3fed3000000000,[0x33d122c4500b400,0x4f23391119040,0x310233c011448a0,0x286073010f1c880,0x80dae4112591980,0x9dc61447222c00,0x440e9330a490da0,0x115c61bc890c800,0x8a2523cf233800,0x311e72c4520c000,0x82441446f3acc0,0x20e22921d003020,0x1a1c7248500b000,0x11e7144ae32820,0x40da42b0d0924e0,0x11e809cd2144a0,0x115c61bc8a0a400,0x20e223b8cc04820,0x21dc61c44c0a800,0x29a4243c6d0c000,0x29a4243c8d0c000,0x3164243c6d0c000,0x1a1c6248100b040,0x29a4243cf00b400,0x19c71446f22820,0x80e3338b224440],[8775,8771,2,196,1408,172,188,1184,1076,699,1692,1792,940,2200,5,1940,1552,1928,2080,1804,57,1856,65,61,568,2176,2072,1416,2108,1920,1684,1800,1164,69,836,1568,1688,432,17,703,312,2068,33,1548,700,13,964,5291,29],[0x11941ee6b169520e6290620802300042b,0x11941ee6b169520e628c8208023200433,0x11941cf63569520e3218a20802320044b,0x128c1ee6b16a4a0e62906208023600554]),
(0x25c08632227096034c3b0ce3ffa3000000000,[0x38d0623c302c840,0x4c724452438a0,0x1ca20a07234480,0x31067138b20a400,0x41467144920b400,0x95c83449202ce0,0xa1c5244cc048e0,0x41c23040b214480,0x395c8344920bc00,0x19e481188f09400,0x29c2303c91148c0,0x398611390f04880,0x18a4743c8d340a0,0x1160643c8a1b4e0,0x21c411b8b034800,0x39a0523d0a1b840,0x49073148310401,0x3a1e42c0ca1c440,0x124531c411b900,0x385e490071138a0,0x92230490c3b8a0,0x1a242b90b3a820,0x111e8340a93a860,0x9a23048ab3b900],[8775,8771,10,448,2,1408,196,1160,444,184,1672,699,1536,1948,13,2080,1816,1684,2064,65,1856,1168,1976,1432,2176,1088,2076,1808,5,57,1568,1792,708,2196,2116,824,1944,956,1344],[0xe8be505a98d488c339420220232004b1,0xe9422f6256d50cc239488080232004b4,0x128c1ee6b16a4a0e62906208023800570,0xe83e514a98d594c718820220232005c1,0xe9460f62d2d51cc518888080232005c4,0xd9460f7316a4a0e6290620802163c080,0xe945f05b12d51907290620802263c480]),
(0x274086c2239091837038cc9bff8b000000000,[0xa1f238e0501a20,0x80c72c07243c80,0x3146713c920ac00,0x412238082c3c800,0x9da381a3203d00,0x30a472b90922c60,0x3922580c0e44820,0x960643c8d048e0,0xa1f23b4d1040a0,0x5ed3a24681620,0x3d0a09da581a20,0x3890e28e4130080,0x8c06f434ec0a800,0x38e048883203900,0x90a2919161601c0,0x8448f434ec0a800,0x8448f434f20b000,0x5053c85124060,0x5063c85124060,0x9e4543c5134000,0x41c26048712c040,0x38de8344ae0c800],[8775,8771,2,196,1216,428,188,1432,824,1664,699,2188,2048,1172,1820,1568,1944,57,1808,1976,1920,5,1416,2176,1092,1176,2080,65,1548,1428,700,1940,29,1800,1552,2208,952,548,1804,2232,25,1336,33],[]),
(0x1c610080f22870c601cc2f0f83dfef000000000,[0x31ca3244500a000,0x40064894d238440,0x1122508d06048e0,0x10c050bcd13ac80,0x214661403243ce0,0x315113b85009000,0x214c70bc1213860,0x45073148310401,0x418b1230520c000],[327,12867,552,1296,548,38,10,444,2,184,13,5,708,707,1940,33,1928,2068,1812,1816],[]),
(0x1c630080f22870c601cc2f0f839fcf000000000,[0x398a3244500a000,0x10e24094063c900,0x31c721200489420,0x38ccd03d0411620,0x2906811cd20bc00,0x304b12305243800,0x45073148310401,0x18827034b142e40,0x418b1230520c000],[455,12867,38,676,18,1296,10,444,436,2,172,21,13,5,1928,1816,1672,2072,1792,1948,707,1540,2104,1692],[]),
(0x2a508632227096034c3b0ce3ff5a000000000,[0xb91222cf133000,0x19a0523d113c840,0x121e42c0cd3c860,0x82274387233080,0x304a8044521ac80,0x10201395091c880,0x221c33c41234020,0x80a2919da8911e0,0x21e220c0d21b900,0x1960643c923b440,0x20600448ec1c440,0x10d283b40f940a0,0x221c33c4100a8c0,0x19a013c45223d00,0x8860b2198372240,0x202274387233020,0x21a013c4521b900,0x19a01144f243c80,0x3891223c3028cc0,0x40d8d20a2190200,0x9a48044ae22c60,0x11e482c00f22460,0x11e482c0291bc80,0x905310116271580,0x196001490f3b480,0x10e4543c103b4c0,0x412430c0d13b040,0xa1c5248113b0c0],[8775,8771,8767,1092,960,1180,956,1568,824,1432,1820,1696,2192,2060,1940,699,1672,57,1796,436,1408,25,2188,1928,560,61,1808,2080,1540,69,1536,320,17,1988,1684,2200,36,1412,1816,1172,176,1160,1932,1552,2220,2076,21,568,1676,700,1948,5291,13],[0x10945ee6b12b520a438c201182340041e,0xf93a114adac508a838c8608023400554,0xe7c6505a92d60104114233982340058a]),
(0x26c08a323c10c601cc07cae3ff93000000000,[0x80d22bd0e19040,0x8066138ef248a0,0x80a8344523b880,0x1a1e71181024820,0x80e543871248c0,0x7860b2024370a20,0x320a33c00c14880,0x7820b2054370a20,0x41c441c4ad0c800,0x298601391222420,0x822b215e772240,0x219e51b8520c000,0x29964938ec0a400,0x221e71c4520c000,0x199e7148900a400,0x1a1e5148900b400,0x18a4443cd00b400],[8775,8771,10,448,2,1408,196,1160,444,184,1672,699,1920,13,2080,1564,1560,1928,1696,1792,2056,1556,65,2176,832,57,696,5,964,69,17,2072,1984,1568,1176,572,2240,2104,1348],[0x108be4e6a98b4950621c6208023800543]),
(0x29508a323c10c601cc07cae3ff6a000000000,[0x219e5138720c000,0x314e14387223000,0x1a1e511c920b400,0x80a433cee1c840,0x95e61b85224400,0x7820b2052370a40,0x419a51b0513c240,0x789cd20d2180240,0x8a1cd30d8590600,0x82432bcee22c40,0x316012445243860,0x99e51b85122800,0x99e51b85224400,0x29a477202c24400,0x312222c02a43860,0x92201b90a33ca0,0x219e51b8500a800,0x219e80c00a13860,0x20207148c91bd00,0x11248040af1a4c0,0x9c7248af32420,0x8960b3058372240,0x2020133d0e1c840,0x11248040ef32460,0x28648044ee32c60,0x18a2744830334a0,0x15e70c84b1b880,0x192220c0b233d00,0x209c8048cf0a4a0,0x282240c8ce1ad00,0x112430402f32500,0x312220c0b21b900,0x121e71c81023420,0x2a1c73481123020,0x416073485123060,0x80a29191a8519e0,0x40a271c8b033420],[8775,8771,8767,1092,832,572,1568,1168,568,1816,1436,2064,1676,1928,2196,1412,699,1696,1560,188,1936,61,5,2200,1564,1408,69,2056,448,2104,13,65,948,2072,1556,2180,36,33,1672,1428,320,444,1160,1808,708,9,5291,21,316],[]),
(0x2c308a323c10c601cc07cae3ff3c000000000,[0x121f221a2180060,0x1de8094521ac80,0x191a58063213d00,0x2a1c331c1223020,0x21a208046e44840,0x440f1334921b040,0x844cd23d0e1a840,0x444e4940ac1b440,0x789cd20d4188200,0x23d121386188200,0x10c26040f243c80,0x9de50488b1a440,0x216068844e1c900,0x82442bcce12c60,0x824433cee12460,0x10d06248112c0e0,0x221e71c8510c000],[8775,8771,10,452,2,1152,172,188,184,1408,1928,5,1436,1816,1672,699,2080,57,1812,1568,1088,2056,65,1180,1428,2208,2072,2184,1560,13,696,1936,804,2224,1696,703,576,17,1332,33],[]),
(0x3a4086c2239091837038cc9bfe5b000000000,[0x305c03c4521bc80,0x4d21c0a43c500,0x205c03c4501c8c0,0x1c44c31160905c0,0x11d062b82924860,0x81042c4521b4c0,0x198040b8b13c840,0x47223c462c4e0,0x960643c8d048e0,0x20e06444ec04820,0x91e8340b13c800,0x5033c450248c0,0x21a033c5120b800,0x19a488882e22c00,0x31e2523c6e0a800,0x30de43c4ae0c800,0x9158642c8d1a440,0x31e251bc8e0a800,0x18a282480e33020,0x21e281c0ce0a800,0x11e8340b10a8e0,0x90d311116771580,0x9622048cf23460,0x18a273488e0ac00,0x80a33c51223cc0],[8775,8771,2,196,1184,1088,1432,828,180,1920,699,1664,1552,1820,2188,57,1172,1568,1976,2048,1800,2200,1684,69,1416,13,292,188,1948,5,2176,2076,61,1816,1420,428,1544,65,1180,952,33,576,25,692,836,1548,5291,1160],[0x10939f14b1ab50c46290e80802300048b])]

set_option maxRecDepth 9999 in
private def da_18_14 : Ds := [
(0x1c68008632227096034c3b0ce2ff7f000000000,[0x4101009e2511860,0x184122888689d00,0x45073148310401,0x30d12104e42c400,0x8946612c8f0b400,0x398441b8af04820,0x11da6911e81c0a0,0x3002521e2e14860,0x20c403a0d00c8a0],[327,12867,936,1308,932,38,10,444,2,184,5,21,25,707,1792,33,952,1816,1940,17,2056,13,1976],[]),
(0x1c61008a323c10c601cc07cae3dfef000000000,[0x1a1e5144900b400,0x1809214427418a0,0x45073148310401,0x30e3241025100e0,0x315043b8510b000,0x4e32bd0b14480,0x206051805233d00,0x749ec22e0148140,0x849ec235c248d40],[327,12867,552,1296,548,38,10,444,2,184,5,29,21,707,13,2056,1792,33,1920],[]),
(0x1c70008332079078043c70ce61feff000000000,[0x1c5051189009c00,0x8c4629c1244480,0x45073148310401,0x8ae3222419c20,0x2145230c0744420,0x419c419c520c000,0x398a823c510b400,0x80c33b89213d00,0x749ec42e0148140],[327,12867,1064,1312,1060,38,26,956,18,692,21,10,2,5,707,1800,29,2072,1840,1944],[]),
(0x3680958227108383e031c53bfe97000000000,[0x106257a20d3c800,0x38404288d01c900,0x1b9122acec224c0,0x21c26138111c8a0,0x8871340853c800,0x19a474384922ca0,0x7c4cd3c0520b800,0x2d3040041891e1,0x395e480c520b800,0x7c4cd3c04e0a800,0x11d101c4b209000,0x844ad3bc4e0a800,0x825111da679600,0x11da5792110c800,0x191227224c32ca0,0x221c21c8eb2b0c0],[8775,8771,6,2,324,320,1440,1076,699,1664,316,57,1920,2104,1820,9,2048,1176,2192,1556,1804,812,2176,1172,676,2076,1812,1216,69,1548,1964,61,1948,1164,2204,560,1212,8763,29,13],[0x128c1ee6b16a4a0e62906208023a00570]),
(0x383094c225908983b034c59bfe7c000000000,[0xbd12040c93b480,0x310411bd113c800,0x199847222b148a0,0x2406f2b4f104820,0x83cad3a4920b800,0x91257a20d048e0,0x10c110b8872c8c0,0x188873143104900,0x7c0c9234f102820,0x9da24910f04240,0x3440e22caf1c840,0x83ca9234f10a800,0x115647222c1c8c0,0x1c84c31561881c0,0x2062091da280de0,0x5457a209234e0,0x6457a209234e0,0x4e52484f34100,0x39028048b01bc40],[8775,8771,10,452,2,1152,192,1416,188,440,1544,703,1664,1820,13,2200,1936,1568,69,2192,1732,1816,956,1556,1432,2076,2064,1944,704,1988,57,1208,1076,5,2184,836,45,580,2240,2104,5291,25],[]),
(0x3980958227108383e031c53bfe67000000000,[0x104911bcb201cc0,0x10612019a7895e0,0x10032795a681e20,0x3148819c520b800,0x11511240d201c20,0x8c0cd2bc4e0a800,0x888f444f231400,0x844ed2bc520b800,0x81ea115a689e00,0x40da69102912c00,0x11510244e604820,0x3cad0a84681e20,0x308040c90f1c4a0],[8775,8771,14,556,1420,6,2,324,316,308,1164,1920,1664,699,1568,57,1820,1804,17,1556,1180,2176,1432,69,836,1548,2048,2200,65,9,952,8767,704,1072,61,711,5291,29],[]),
(0x2d408ac20f10f0007c61ca9bff2b000000000,[0x48733cb244040,0x8de401451448e0,0x28c813444c44800,0x41e0233c9203420,0xa1c51449203c60,0x20ca1338ec14800,0x111e33b90904820,0x388602bc8b0c900,0x92261c0ae04900,0x195c81449202c20,0x80453c4cf44860,0xa1c723c7214000,0x91d8232c8d1a4a0,0xa0723cca0b900,0x8072140ae410c0,0x21c71bc9112820,0xa0723cce44820,0x21c71bc910c840,0x219c8140720a400,0x8de5144f243800,0x41e222bc6d04820],[8775,8771,2,196,1180,940,1428,692,188,1792,703,1560,1696,1920,2188,2064,1416,1556,1088,5,2048,2072,65,1420,1808,2176,452,1176,1548,2196,1168,816,184,1552,17,1688,1952,576,1800,1692,699,312,1160,1928,5291],[0xf8ca0e6ad4c4a0e42886608022e0051c,0x128c1ee6b16a4a0e62906208023c00534,0x12845ee6b12a5a0e530c8208023c0054c,0x127c22e6a56a620a63904308023c00598]),
(0x2d808b820f10f0007c61ca3bff27000000000,[0x8a07891ee44800,0x21dc6194520ac00,0x844ce43c520b400,0x104801c0ee34900,0xb91200a03891e0,0x804a439e381220,0x104a3400d2244e0,0x391a190ca942cc0,0x88f02480530d00],[8775,8771,14,556,1420,6,2,324,316,312,1164,1920,1792,1696,1560,17,1436,699,1684,53,2048,37,65,1428,832,1180,61,1548,1972,1688,948,9,2176,1084,33,1348,1092],[]),
(0x33808b820f10f0007c61ca3bfec7000000000,[0x2082600cee2c900,0x104127222379200,0x8812799c881e20,0x104b023cc704900,0x291a290ccc3ad00,0x418050c8f018880,0x8450e33c4d0a800,0x8450e33c520b400,0x19dc6214520ac00,0x81ea119c78a200,0x8824a105e7819c0,0x104d23b91120060],[8775,8771,14,556,1420,6,2,324,316,312,1164,1920,1792,1696,1560,17,1436,1548,703,2048,1804,1684,65,956,9,1728,2176,61,1428,69,1688,676,1692,1604,1076,1556,1172,21,1348,711,836],[]),
(0x35808b820f10f0007c61ca3bfea7000000000,[0x18806205122b8e0,0x104127222379200,0x1061201dc879a20,0x8bcae3a84d0ac00,0x104af240f201900,0x83cce448090b440,0x21dc6194520ac00,0x49073148310401,0x311a290cec424a0],[8775,8771,14,556,1420,6,2,324,316,312,1164,1920,1792,1696,1560,17,1436,1548,703,2048,1804,1684,65,956,9,1728,2176,61,1428,69,1688,708,1212,1344,568,711,29,25],[]),
(0x33408ac20f10f0007c61ca9bfecb000000000,[0x92281c0ee048c0,0x80f21c0a624500,0x38de61450b0c800,0x419e43c0520b400,0xa1c61407203c80,0x30c802c44c0c8e0,0x110a1438c904860,0x99c7244521c000,0x99c81c05224400,0xa2243c06f048c0,0x9dc6144921bc00,0x25073148310401,0x49073148310401,0x419e43c04d0a800,0x221c61406a0a400,0x411e6140e90c800,0x19e3444523c020],[8775,8771,2,196,1184,1088,1436,956,184,1920,699,1688,1556,1792,2188,2064,1416,1696,5,684,2048,1804,1692,1808,312,57,1172,1552,428,1420,21,964,816,1560,1952,1168,1548,1572,1160,61,1468,65],[0x10945ee6b12b518a74106208023600447,0x108be4e6a98b494e64088308023600493,0x11941ee6b169520e62906208023c004d4,0x107c64e6a92b61ca6410430802360050b,0x11849ee6b14959d0628c8208023c0054c,0x117c24e6a969618e82904308023c00598,0xd9460f7316a4a0e6290620802203c003,0xe8ca0f62d4d48861010a63a02243c401,0xe8ca0f62d4d490a3118e808022a3c403]),
(0x2d808b820f10cc019c61ca3bff27000000000,[0x1041279a2881dc0,0x1048e1c0a834800,0x887123912018a0,0x810a13a0579a20,0x881243a0579a20,0x888f1c4f241400,0x49073148310401],[8775,8771,14,556,1420,6,2,324,316,312,1164,1920,1792,1696,1560,17,1436,1676,699,57,1428,61,832,1964,1952,2048,9,696,1816,2176,1732,956,65,711,8763,69,33,1348,1092],[0xd9460f7316a4a0e62906208021c3c007,0xe7c6505a92d61c86284031202143c401]),
(0x35808b820f10cc019c61ca3bfea7000000000,[0x8900344702c8e0,0x886f240e604900,0x105d201e0579a20,0x888f1c505048e0,0x140a873cd20c400,0x49073148310401,0x8bcb03b84b0a800,0x41e067902d14800,0x40e05310520a400,0x38e26290520ac00,0xb911815e650800],[8775,8771,14,556,1420,6,2,324,316,312,1164,1920,1792,1696,1560,17,1436,703,57,1836,9,1964,1088,1428,61,65,1816,2052,1548,956,1732,2204,696,2180,69,1184,1208,804,711,5291],[0xd9460f7316a4a0e62906208021e3c007,0xe8c1f25316d494e6204031202183c401,0xe8c1f25316d49507204061882283c403,0xe8c1f25316d4a0e62906208022c3c407]),
(0x1c61008ac20d90c601cc64ca9bdfef000000000,[0x418701448709400,0x10c1241c2531220,0x28106184e414a20,0x3146e1448809c00,0x41c6f1448609400,0x8124873cca0a400,0x188d12b432430e0,0x3a0910b41213c60],[327,12867,552,1296,548,38,10,436,2,188,13,196,5,21,29,707,1920,1816,1792],[])]

set_option maxRecDepth 9999 in
private def da_18_15 : Ds := [
(0x1c60308ac20d90c601cc64ca9bf9fc000000000,[0x314411b8f103080,0x316201849238900,0x394521910030620,0x30c2204512290e0,0x28c4720620448c0,0x3a220184c4148a0,0x4a833c52238e0,0x314611390c04880,0x808a33e47821c0,0x11d882b4cb8c860,0x781ae9052782140],[455,12867,12863,38,164,1284,10,432,428,2,1280,436,1544,13,1416,5,1816,1812,2072,1728,580,1936,29,1852,33,2064,699,1468,21,1088,1600,1556],[]),
(0x1c60708b820f10cc019c61ca3bf1f8000000000,[0x4102714403348a0,0x11805404903c860,0x1c40b430e6215a0,0x1910c3accd2ca20,0x2902b14408198e0,0x310f228c510a000,0xa1d201e05119e0,0x119e48140e0c900,0xb90a101e681520,0x91d2478c4d0ac00],[583,12867,38,292,6,2,1280,14,556,564,1420,560,9,1952,1548,1816,1676,17,1088,2080,1436,2072,832,1464,956,699,2096,1468,320,29,21,1692],[]),
(0x1c60108ac20f10f0007c61ca9bfdfe000000000,[0x218a81c0510b000,0x284073444324900,0xa0c723c7088040,0x220412c4071c8c0,0x219c7194510b000,0x21cb21a05109800,0xa0508d0e248c0,0x45073148310401,0x9e050089243cc0,0x4048233c723c000],[327,12867,40,1280,36,38,1084,568,29,13,196,21,9,707,25,1924,1796,1928,1804,1948,1800],[]),
(0x1c60308ac20f10f0007c61ca9bf9fc000000000,[0x218a81c0510b000,0x3882304488348a0,0x28d122062638040,0x388602bcd10ad00,0x198124442711480,0x320a321c520c400,0x40222184e5248c0,0x45073148310401,0x8a0501c9243cc0,0x90c2020b21c0e0,0x785ae9012752200,0xe050890e248c0],[455,12867,38,164,2,1280,1084,568,832,5,2080,21,9,1948,1800,1928,13,1804,1076,1696,707,956,25,440,1952,1692],[]),
(0x1c70008cc2079078043c70c999feff000000000,[0x290e8340510b400,0x29c64088d144800,0x18511010c53c840,0x8ae3222419c20,0x398a823c510b400,0x404e53406f04880,0x45073148310401,0x20a723c5034820,0x80471bcae34900],[327,12867,1064,1312,1060,38,26,956,18,692,29,10,13,2,196,707,1792,21,2064,1944],[]),
(0x1c60308cc2079078043c70c99bf9fc000000000,[0x398a823c510b400,0x19cc40c41241440,0x110d23a0a018620,0x404e2018722bc80,0x188e0338b10ad00,0x10c310208e2c8c0,0x4832b8d014900,0x10cc53b11222e20],[455,12867,12863,38,164,2,1280,26,948,940,18,10,1944,1688,21,1084,29,5,13,1092,1824,1432,2064,1800,2080,1544,703,1952,1856,1416],[]),
(0x1c607099820f10f0007c61c33bf1f8000000000,[0x41823144053c880,0x20ce1438cb04840,0x10408298723c080,0x70570009e351120,0x4443a0722bcc0,0x7a50e3a84d0ac00,0x399e3414520b400,0x391e540c510ac00,0x9cf0ca0450d20,0x89033b8cf04880,0x38c80414520c4c0,0x28a20204e334900],[583,12867,38,292,6,2,1280,30,22,14,832,1084,568,1436,9,2068,1804,1948,1684,1556,1420,1964,25,560,41,33,699],[]),
(0x10887c640220f09c031c3e0bc37fbf000000000,[0x8158440c510b400,0x11a0328512010e0,0x41073148310401,0x1820821a4728820,0x9a12408a019c80,0x4e511a1243880,0x410c728c520c400,0x21a0828c4f09c00,0x190f03143243c40],[323,12871,2232,808,1304,804,38,18,14,700,6,2,21,2188,9,41,1792,711,33,29,2224],[]),
(0x1c6200847210f08383e05e0dc3bfdf000000000,[0x1902e040d13a0a0,0x4723162722040,0x220f13046011640,0x444a0310233bc40,0x19c3003911218a0,0x29a0079c9243860,0x45073148310401,0x29a02720ef24860,0x19de1720d02c880],[327,12867,680,1300,676,38,14,572,6,2,308,9,580,25,1664,1536,2060,707,45],[]),
(0x1c6180847210f08383e05e0dc3cfe7000000000,[0x88723c48501900,0x8b1204c3448e0,0x38412408a3890c0,0x3910628c520c000,0x404d22887101c80,0x45073148310401,0x19a02720b23bc80,0x806b2464511cc0,0x20ca23c9100b800,0x1ca0623ce92a9c0],[455,12867,12863,38,548,1296,6,2,304,300,14,1292,308,1536,9,17,1408,1696,708,1664,1840,1812,699,2068,576,25,1728],[]),
(0x1c6070878217109c031c51cc3bf1f8000000000,[0x18a20285043c8c0,0x38ccc4022228480,0x41cb22185108c00,0x290f230c510a000,0x309670048f2b860,0x28ccd3822240480,0x100ea0be46821c0,0x21cc028c5244420,0x21c38182f148e0,0x45073148310401,0x20d464944c0ac00,0x9a4f3a1c501040],[583,12867,38,292,6,2,1280,18,14,684,692,1420,688,9,21,1676,1548,12863,1820,2080,1816,41,1604,1840,2096,1964,320,707],[]),
(0x3d009b021e10b8023c43c27bfe2f000000000,[0x10e08715f10c800,0x38808184ae248c0,0xc47098922c100,0x21da359a49430a0,0x10dc68a21203c20,0x9120b3218368920,0x25073148310401,0x10e2679e120b800,0x18831049e4819c0],[8775,8771,10,6,2,452,448,1440,444,1920,440,699,1180,1688,1556,1792,53,1680,1956,13,952,1436,2048,1696,61,708,2176,1684,1168,832,1084,1604,1216,57,17,1552,711,69,1476],[0xe945f05b12d518a41a0e208023a00417,0x128c1ee6b16a4a0e62906208023e005e0,0xd9460f7316a4a0e6290620802223c00f,0x128c1ee6b16a4a0e6290620802403c40f]),
(0x50d848b8c0f0380061c49ca39feff000000000,[0x7122628c4d0ac00,0x239120082729860,0x21d219c44094c0,0x711e538c4c0ac00,0x7120530c4d0b000,0x8ca057a02902840,0x20e3088cf2c880,0x449e68c02902840],[315,12871,1064,1312,1060,38,14,564,6,2,320,17,312,9,29,1420,2176,711,25,21],[]),
(0x1c20f09b021e10b8023c43c27bfff0000000000,[0x214e33481113020,0x188b023cd20a000,0x18a0849df20b800,0x10e047212f04820,0x39503310520c400,0x189c8499f00c800,0x29963622513b480,0x1008e2bce80ac60,0x2924d3996888d80,0x3a1812144b34400,0x82467c1091b840,0x189103c8c509000,0x2922369e4c42cc0],[12867,12863,18,10,6,2,688,1552,420,711,1152,684,692,1424,1952,49,1680,1820,944,13,1724,1572,1076,37,1600,1560,1068,21,1592,1348,1196,65,57,832,69,1604,707],[0x11941ee6b169520e629062080240205d0]),
(0x1c60309b021e10b8023c43c27bf9fc000000000,[0x288262441240ce0,0x18831018f244080,0x40c443943234400,0x2a0863822114860,0x49c88044a1a5e0,0x31213a90e5c5e1,0x2a182598923b620,0x46a149e471e00,0x5e784869129c0],[455,12867,12863,38,164,1284,18,688,10,448,1424,692,2,1280,21,5,1800,1552,1928,1680,452,13,2056,1560,832,1440,2072,699,1436,1464,1084,33,29,964,184,1724,1592],[]),
(0x1c607099821b10ac029c49c33bf1f8000000000,[0x38c2814404348a0,0x104c8280f01c880,0x20ccb2822138900,0x1982d1440741480,0x21967695928a060,0x101474964f74020,0x89c88024a7a4a0,0x3111228c5109c00,0x1c64c41967215a0,0x953281de6101c0],[583,12867,38,292,6,2,1280,14,556,564,1420,560,9,1952,1548,1820,2072,1676,1940,17,940,1728,2068,1464,1600,1084,1076,1476,1724,1812,707,1344,33],[]),
(0x1c60f09b021e10b8023c43c27be1f0000000000,[0x80461a0f22bc80,0x188b0238d209c00,0x10c0f0c94881dc0,0x18947499d20c000,0x39503310520c400,0x8040a1b5c2499e0,0x18a077c9ca0a400,0x3a1812144b34400,0x1008e2bce80ac60],[12867,12863,18,10,6,2,38,420,8875,688,1552,684,13,692,21,1424,1680,1820,1280,1952,2072,944,1700,41,1572,711,820,1724,1464,832,1728,12859,1068,1600,707,1732],[])]

set_option maxRecDepth 9999 in
private def da_18_16 : Ds := [
(0x2d808b8a0f104385e061ca3bff27000000000,[0x121b279a2708200,0x104911bcb241c00,0x104a3400d2244e0,0x2196861dd22a460,0x1942e0218730880,0x121a57c4f20c000,0x3120590c4c0a400,0x89b2021e689e00,0x1062679e1243400,0x4122628c520b800,0x824f121a689600,0x102500a1a478e20,0x8a4f021a589200],[8775,8771,14,556,1420,6,2,324,308,1164,560,1664,699,1824,2048,1436,17,1560,832,1180,2208,1964,65,1428,9,2176,2080,708,1712,1476,61,2232],[]),
(0x247c82721b10ac029c49cec3ffb8000000000,[0x1048f1b91229c00,0x105e7599d22a400,0x398851a0520c000,0x29de37103204440,0x824b115277a1c0,0x1c4d2430ad240e0,0x444502b4f223c60,0x244d21a18581da0,0x1024b0952478dc0,0x22180815a734460,0x19da0620d124240,0x7b9092ac510a800,0x102482846f32c80],[8775,12863,14,580,6,2,1152,300,1548,1084,1456,564,9,1820,1676,1408,707,2188,1708,69,1688,1860,804,2204,1696,952,1840,1724,17,1580,1428,820,684,65,711,53],[]),
(0x278c847217109c031c51cdc3ff87000000000,[0x104af244c704900,0xbcf202d0e89840,0x194d012240204e0,0x80e612d0e24460,0x804a345c879d60,0x104b123cf201900,0xc4d2009677a1c0,0x2a08138c10148c0,0x11cb12391209800,0x49073148310401,0x28d092324081da0],[8775,12863,18,14,676,1164,6,2,300,688,692,1548,1408,707,2176,69,1176,1676,21,1820,1708,53,964,1696,57,1724,1456,1084,61,1216,9,12859,65,25],[0xc8be506a5ca599071040520c1fe24087,0xc8be124b5ca5a0c71040520c1fe28107]),
(0x102780887a08f05c051c6e0bc3ff87000000000,[0x2904f0c0f219900,0x394861a0520bc00,0x31187194500a400,0x881271d8889960,0x32183714520c000,0x2161219d28799a0,0x4cb1464871d80,0x38e68b10b12820,0x21460448d013c20,0x195f2219a849e00,0x49073148310401,0xba290196860940,0x2154849e0d33c60],[12871,12867,18,14,676,1164,6,2,300,1408,692,711,304,1536,1676,1952,21,1964,1560,1436,61,1988,1212,2096,1604,2080,1692,1984,1084,1588,1828,1836,2232,1444,2228],[0xd9460f7316a4a0e6290620802123c100,0xe8c1f25316d4a0e62906208021a3c500]),
(0x678c847217109c031c51cdc30f87000000000,[0x394861a0520c000,0x30141489e558dc0,0x228ed2a59219a00,0x13ceb0c4d272000,0x534cc924af22c60,0x7c9c159a2912800,0x1390b899f201c20,0x384b13200490c40],[12871,12863,18,14,688,1548,6,2,38,676,8875,300,21,692,1676,9,1408,707,1292,25,1820,1952,41,1708,1580,1432,964,1724,1956,1304,1084,1828,1592,2228,2224,1456,2240],[]),
(0xa47c82721b10ac029c49ccc3ffb8000000000,[0x20c30144c5448e0,0x414440c40f3c860,0x105e7599d22a400,0x18430b4ab42480,0x22192815a719a20,0x20c510c0b239900,0x3c4502b10e24860,0x824b115247a1c0,0x244d219da582180,0x9803130ab224e0,0x3924540c510c000,0x64f1152771160,0x1c4ca21da881580,0x21da8616061ca20,0x10649281c379960,0x115245c8cf0b800,0x1a18581a32234e0,0x1024b095267a1c0,0x100a90c96478dc0],[12871,12863,14,6,2,292,1152,560,1548,711,564,684,2196,1216,1676,25,1820,1860,816,1952,1688,812,9,45,804,1580,1084,952,1592,1724,8871,57,53],[]),
(0x1278c847217109c031c41cdc3ff87000000000,[0x2904c0c0c81c8e0,0x804a34567721e0,0x144d279d6072020,0x400440b4f12bc60,0x11904080f22bc60,0x32c8f1b84c0a400,0x214500b1063c860,0xc4d2009677a1c0,0x291a681d281c980,0x214cd1c24762120,0x81313096570de0,0x28d9222127819a0],[12871,12863,18,14,676,1164,6,2,300,707,1408,692,1084,25,1840,1696,1564,1432,1580,21,1676,964,49,9,57,812,1176,45,2232,816,2240],[]),
(0x4287c847217109c031c51cdc3ff78000000000,[0x214500c4f219900,0x388250188e1c900,0x38023130c9238a0,0x2a182818911c8e0,0x21460448d013420,0x89c64a1677c800,0x192873ceb12820,0x2146c449a688a00,0x119327216009de0,0x2154669e3043060,0x194ed2464682180,0x224a819c2c14000,0x88c9049c57a160,0x49073148310401,0x29da120c1043040],[12871,12863,18,14,688,1548,6,2,292,1152,692,711,300,1676,1408,2084,1180,1204,21,836,1432,9,61,2220,1076,1580,812,65,49,1212,1696,1344,707,69,1592],[]),
(0x847c62721b10ac029c49cdc3b1d8000000000,[0x391011945234400,0x105e7519d22ac00,0x538510be402ad20,0x21c510c0a644860,0x1156778dca0a400,0x19db28158834480,0x21da0815881c4c0,0x1c0b24308d39a20,0x220b010e40384c0],[8775,12863,38,14,6,2,292,1408,300,560,1548,564,9,699,17,1676,1820,1952,1280,2188,1432,69,2212,41,1700,816,1572,1300,2116,2232,2092,1092,1724,1592,2204,33,21,711,29],[]),
(0x49070a878c8f05c051c7fc3c37138000000000,[0x291071c43033c00,0x2144f0c0e644860,0x1048e2acc704900,0x20cac3c2266a1e0,0x31547190510c000,0x2ccc105c849d40,0x138f2029060a560,0x194813985244400,0x88055986a3b900,0x20cb281e267a1a0,0x12cd20052851dc0,0x23ccd2c0f21a220],[12871,12867,18,14,6,2,296,692,711,1676,1856,940,29,932,2072,1692,1460,9,1280,45,21,1348,1080,2088,948,2212,1596,2104,1332],[]),
(0x51070a878c8f05c051c3e0bc37138000000000,[0x29031140e834860,0x892c5a14774800,0x1056e0198748d40,0x2c50d240e61c9e0,0x81325216613980,0x30cb105c848d40,0x29e018a0d21bc80,0x91c050b44b1a480,0x1054891dc902cc0,0x130cb0b9484c800,0x291a8899f281c60],[12871,12867,18,14,6,2,304,1536,692,699,1676,300,296,9,1408,29,1436,1280,932,1204,1568,2212,1072,37,49,1712,703,832,21,2220,2216,2104,57,2116,1596,1588],[]),
(0x1028728788c8f05c041c7fcc3b7138000000000,[0x1c4eb219e8680a0,0x214510bcd241c60,0x1bccc2916889da0,0x2c4f21ad06235e0,0x39523310520b400,0x3248e1a84d0ac00,0x5703094548dc0,0x104128194871d20,0x20e275a1a67b8a0,0x23cd21962859da0,0x1954f311a088560,0x54849dd234040],[12871,12859,18,14,6,2,296,684,711,1420,25,1304,1080,1332,1692,804,1836,1280,1860,1444,69,1204,21,1704,1468,2080,1984],[]),
(0x107849388d7102386e061c63a8f47000000000,[0x21e4628c4a0a400,0x2b0eb1912674940,0x3a024138122c460,0x118040c8ed2bc60,0x44d3be4682220,0x715524a18359c80,0x20cec2adc04a140],[8775,12867,38,18,14,676,1548,688,6,2,308,684,699,21,1420,1664,9,2176,1560,1292,69,2212,41,1332,1952,324,2076,1460,1068,711],[]),
(0x51b049708de100787c013c47a1f0f000000000,[0x215c05212c3acc0,0x30868004f22c480,0x291d2619283ad40,0x290eb619c052120,0x10c040a0b233ce0,0x21d6a29988481c0,0x18a2869df20c000],[12871,12867,18,10,6,2,38,676,8875,436,688,1552,1664,684,1424,21,13,1296,41,1332,1700,2076,2200,1072,699,1596,1588,1348,960,1952,836,29,1476,711,1600],[]),
(0x1078084741b03ac049c61cdc14ea7000000000,[0x3802440871348a0,0x391c628c520c000,0x2310d19a1249540,0x1040b2c64879dc0,0x4a88b1c588941a0,0x104712391239400,0x31213a90e5c5e1],[8775,8771,38,14,548,12859,6,2,324,1548,300,316,17,1408,9,1292,25,1692,1920,1676,1560,2176,2080,33,1312,1956,1088,1556,703,1968,2208,41,2212,964,1304,696,2228,2060,29],[])]

set_option maxRecDepth 9999 in
private def da_18_17 : Ds := [
(0x11580878417039c051c29cc398ec7000000000,[0x1062871a077c800,0x4160490c4a0a400,0x221676164a32460,0x100c70a0922bc60,0x19152499ac2a160,0x1df27160289820,0x1c2312092340a0,0x31213a90e5c5e1],[8775,8771,38,14,548,12859,6,2,324,1548,320,316,17,9,1292,33,1920,2048,1432,1692,41,1568,1300,1956,2176,2084,952,61,692,699,1312,1088,2204,816,1684,1348,2220,1844,711],[]),
(0x11d009b041e03b8043c0bc2791e8f000000000,[0x180261208f3c8a0,0x104653810e248c0,0x471125c579a00,0x230ab3351251d20,0x105e571a3204060,0x221b2614c752d20,0x18a08715f20c400,0x104b0238c71c800],[8775,8771,38,10,6,2,452,448,1568,1060,699,444,1920,13,33,1720,41,1436,2084,1296,2176,2048,2228,1560,1428,560,1792,1340,17,1300,1688,1424,1596,711,1680],[]),
(0x119809584270383831c19c539f0f8000000000,[0x29c2400872440c0,0x80f1448a410cc0,0x89111bcb201cc0,0x55249a027a220,0xc1110094791520,0x1040a3422549de0,0x8a5043ca9028e0,0x1a1c1910eb334a0],[8775,8771,38,14,560,1548,6,2,292,320,1420,564,9,1920,17,1280,699,33,1696,2076,2200,1676,1568,2176,2068,1948,61,1600,2196,2048,836,1068,65,1596,692,1732,41,1976,8767,69,1720],[]),
(0x14781287308f85c051c400dc30f78000000000,[0x6156430c500a800,0x2808c088d21a0e0,0x39072008a1620c0,0x744c942c520c000,0x8b8eb424520bc00,0x29207521b279860],[307,12871,2116,18,14,6,2,700,312,21,9,2176,2060,711,2208,1408,1792,1676,1316,1932,1852,1976,29,25,1712,1952],[]),
(0x145c12633227896034c200763479c000000000,[0x414671448d0b000,0x40ccd0c0a411d80,0x41c401c4d02c820,0x614661248f0b400,0x8cb24004661c80,0x194c111d9223c00,0x15664249264420,0x3158419c520a000,0x4d1224ec71640],[307,12871,10,2,448,184,13,444,25,17,5,2176,2056,21,196,33,2208,707,2076,29,1928,2080,1948,1816,1940,824],[]),
(0x14d812b830f18cc019c01cc3a4f47000000000,[0x144cf0b91281400,0x2300a2b4c75a060,0x100a60a0913c860,0x314801b9120ac40,0x191a6495475c980,0x888f1c0e644800,0x20cc06250a3aca0,0x1003172245819e0,0x1007023cc70c900,0x228b2634c71a560],[563,12871,14,552,1292,6,2,564,556,324,548,17,1072,1696,699,1420,33,1164,1308,2196,2072,9,1816,808,1340,1344,948,1676,1180,1732,1212,1692,12867,29],[]),
(0x155812b830f18cc019c01cc394f47000000000,[0x105c8899e584800,0x20cf22a84c424c0,0x20d266954764960,0x19d49415a620180,0x105e581dc88c800,0x9a6796070c500,0x104a83c07134800,0x1915261d664a1a0,0x224ca2b4675b240,0x5e581a32121c0],[563,12871,14,552,1292,6,2,564,556,324,548,17,1676,699,33,1312,1692,1420,1172,2072,824,25,29,1304,708,1696,2228,2196,1920,1088,1164,1340,1180,1316,1212,964,21,12867],[]),
(0x15d013b031e18b8023c03c8785e4f000000000,[0x22160498ed2a980,0x224cd3a16560140,0x18407118922c100,0x21db25a18a29920,0x18a27821d20bc00,0x21dab4192560140,0x228b2624cb69d00,0x384461808e448a0,0x2154b41927601a0,0x188a70811234480],[12871,12867,10,6,2,703,708,832,1304,1172,1084,820,2212,2088,1436,1836,1696,25,1424,21,1208,45,13,1472,1180,17,1432,1168,1960,1296,691,452,1568,29],[]),
(0x153412ac30f18f0007c00cc399753000000000,[0x38ca11448933000,0x190c12b90c02c40,0x38043404d22bc80,0x28c124302721840,0x9222338f004860,0x218a81c04c0ac00,0x395002187213020,0x399e408c1144840,0x3058820065148e0,0x45123c6871e40],[435,12871,2,1088,956,568,33,21,836,29,17,2204,25,932,9,316,13,1432,1424,1800,1952,5,711,1792,1428,440,1420,1160,1948,2072,964,2064,1300,1084,2180,1296],[])]

set_option maxRecDepth 9999 in
private def da_19_0 : Ds := [
(0x6020000ff00ff03fe0ff87fc7fcffbffff000000000,[0x314f220c530a000,0x90467100ca2a480,0x6b1c95c25154de0,0x73d916ad5384920],[331,66,1088,2208,58,54,50,46,42,38,1992,26,22,18,14,10,6,2,2340,968],[]),
(0x4020000ff01ff03fe0ff87fc7fcffbffff000000000,[0x314f220c530a000,0x90467100ca2a480,0x5c6534b9af62a00,0x8cc22926702240],[331,62,58,54,50,46,42,38,2120,1092,26,22,18,14,10,6,2,2340,968,2208],[]),
(0x40300007f01ff03fe0ff87fc7fcffbffff000000000,[0x94602091234ce0,0x314f220c530a000,0x10647180ca2a480,0x7c1d262d3154da0],[8523,2,6,10,14,18,22,840,2208,2204,38,42,46,50,54,58,62,459,2116],[]),
(0x40380003f01ff03fe0ff87fc7fcffbffff000000000,[0x6c1734bd8a74640,0x290f230c530a000,0x6b1e68256e8c940,0x20468100f2324a0,0x7ba126b17354520,0x190b30224711820,0x9258e52da2801e0],[8651,62,58,54,50,46,42,38,30,26,1092,2200,18,14,10,6,2,2120],[]),
(0x403c0001f01ff03fe0ff87fc7fcffbffff000000000,[0x7b1ab7413394540,0x20468100f3348a0,0x62620849ae53d60,0x9312e52da1801e0,0x7c1aa9456e4cd80,0x4d073148310401],[8779,62,58,54,50,46,42,38,30,26,22,1092,2196,14,10,6,2,2304,2120,65,584],[0x2728c1ee6b16a49cc520c4102000041e01]),
(0x60300007f007f03fe0ff87fc7fcffbffff000000000,[0x118a819033048e0,0x314f220c530a000,0x10647180ca2a480,0x6b1c95c25154de0],[459,66,1088,2208,58,54,50,46,42,38,30,2204,1992,12619,22,18,14,10,6,2,840],[]),
(0x60380003f003f03fe0ff87fc7fcffbffff000000000,[0x290f230c530a000,0x28888184f334800,0x4ad8e54a00685e0,0x7ba126b17354520,0x6b1f34b9515c240],[12747,2,6,10,14,18,30,26,1092,2200,66,58,54,50,46,42,38,587,1992,1088,33,712],[]),
(0x603c0001f001f03fe0ff87fc7fcffbffff000000000,[0x639534b571941e0,0x5256d64251715e0,0x110060cca3448e0,0x41cc42cc111c040,0x5a58e54a01689e0,0x7ba126b17354520,0x526128adc5699e0,0x5a54c84a22785c0],[12875,66,8903,1088,30,26,22,14,10,6,2,58,54,50,46,42,38,2196,1992],[]),
(0x5001f010000ff03e00ff87fc7fcffbffff000000000,[0x2a2233105209c00,0x5b53353a0f94580,0x314f140c020cc80,0x4a9708c9e569180,0x4a9f28ada270580,0x29268018411c4e0],[327,12875,964,26,22,18,12487,2080,54,50,46,42,38,10,6,2,1984],[]),
(0x7020000ff00ff01fe0ff87fc7fcffbffff000000000,[0x314f220c530a000,0x90467100ca2a480,0x5ba127b53154d80,0x8cc22926702240],[331,66,62,1084,2208,54,50,46,42,38,1864,26,22,18,14,10,6,2,2340,968,69],[]),
(0x70300007f007f00fe0ff87fc7fcffbffff000000000,[0x19847290120cd00,0x736127b17354520,0x625505b5e074a20,0x314f220c480cc00,0x8251c90a22cc0],[459,66,62,1084,2208,54,50,46,42,38,30,2204,1864,16715,22,18,14,10,6,2,840],[]),
(0x70380003f003f007e0ff87fc7fcffbffff000000000,[0x28cf33490120040,0x290f230c530a000,0x20468100f2324a0,0x736127b17354520,0x929835a44e0b400,0x20406195133c840],[587,66,62,1084,2208,54,50,46,42,38,30,26,18,14,10,6,2,2200,1864,16843,69,712],[]),
(0x703c0001f001f003e0ff87fc7fcffbffff000000000,[0x3150301c5023c20,0x41ca234c1024460,0x20468100f3348a0,0x6c24f6457353920,0x736127b17354520,0x531316ae01709e0,0x929835a44e0b400,0x4ad517b202701a0],[16971,66,62,8903,1084,30,26,22,14,10,6,2,54,50,46,42,38,2196,69,33,715,584,73],[0x2727b9b18316a48c41020e629000241e07]),
(0x7820000ff00ff01fe07f87fc7fcffbffff000000000,[0x390d21942814c00,0x90467100ca2a480,0x2490938c4609400,0x4e307b9ac5a921,0x8cc22926702240],[331,66,62,58,1080,2208,50,46,42,38,1736,26,22,18,14,10,6,2,69,20683,29,968],[0x25362d4983dcd8a062080e62900004020f]),
(0x78300007f007f00fe03f87fc7fcffbffff000000000,[0x19847290120cd00,0x83dcc8cd276a160,0x10647180ca2a480,0x310f21942814c00],[459,66,62,58,1080,2208,50,46,42,38,30,2,6,10,14,18,22,2204,840,5303],[])]

set_option maxRecDepth 9999 in
private def da_19_1 : Ds := [
(0x78380003f003f007e01f87fc7fcffbffff000000000,[0x290330224711860,0x290f230c530a000,0x20468100f2324a0,0x83dcc8cd2659da0,0x9046c1016551120,0x20ca8008f20ccc0],[587,66,62,58,1080,2208,50,46,42,38,30,26,18,14,10,6,2,2200,712,20939,69,5303],[0x25362d498c1ee698a441c6208000240e0f]),
(0x783c0001f001f003e00f87fc7fcffbffff000000000,[0x7262c7c16669540,0x18665100e434900,0x399c3414500bc00,0x31caf44e2371200,0x8be0874cec334a0,0x6a9624b2501b800,0x535305b1f374a20],[715,66,62,58,1080,2208,50,46,42,38,30,26,22,14,10,6,2,2196,33,69,1736,8903,73],[0x27283dcd8b16a49cc52206208000441e0f]),
(0x7e0001ff01ff03fe0ff83fc3fc7f9feff000000000,[0x5a9b1626087cdc0,0x2490009ca61cc40,0x262b701a353d81,0x8cc22926702240],[331,66,62,58,2248,1076,1072,1068,1696,38,1060,1312,50,46,42,968,24779,26,22,14,2,53,18,200],[]),
(0xfe0001ff01ff03fe07f83fc3fc7f9feff000000000,[0x3948890c460cc00,0x7293062e337a1a0,0x8296aa2819981],[331,66,62,2248,1080,1076,46,42,38,1060,1568,26,22,18,14,10,6,2,1824,54,968],[]),
(0x1fe0001ff01ff01fe07f83fc3fc7f9feff000000000,[0x73d916ad4884d20,0x384689104604ca0,0x8296aa2819981],[331,66,2248,1084,1080,1952,1076,58,1072,54,1068,50,46,42,38,968,26,22,14,10,2,18,6],[]),
(0x3fe0001ff00ff01fe07f83fc3fc7f9feff000000000,[0x7b933531ab84500,0x314f220c530a000,0x3cd1230c4509000,0x8296aa2819981],[331,62,58,54,50,46,42,38,1060,2080,2248,968,26,22,33,18,65,14,10,6],[]),
(0x5001f0180007f03e00ff87fc7fcffbffff000000000,[0x2a22321c5209800,0x11813205051c4e0,0x198a81103104ce0,0x5b53353a0f94580,0x62df24aa01681c0,0xa67190a644420,0x4a9708c9e569180,0x414e3310530c800,0x73e516b17354120],[455,12875,12615,836,22,18,2080,54,50,46,42,38,2076,10,6,2,30,2320,715,61,1984],[]),
(0x5001f0070018f03e00ff87fc7fcffbffff000000000,[0x104b3244c041c60,0x188b12051339800,0x5b9896c23254de0,0x4adf28a9c1601a0,0x735908c9eb54d20,0x53e538458e6a560],[12743,12875,54,50,46,42,38,30,22,18,832,2064,583,10,6,2,444,1920,1860,61,2120,1092,8895],[]),
(0x5801f0070018f03e00f807fc7fcffbffff000000000,[0x188b12051339800,0x104b3244c019d00,0x4bdd08a980585a0,0x635f374a3052560,0x6b2115a9f274d20,0x62dd27b53354600],[12743,16971,30,1092,2072,18,2064,10,6,2,22,58,440,8895,50,46,42,38,583,1920,61,832,13,1736],[]),
(0x5c01f0070018f03e00f807c07fcffbffff000000000,[0x10cd1284e444c00,0x188c72c4930a000,0x4b9ab7c60150180,0x80451a0d33c480,0x7b9a28cc0c0ac60,0x62d2d542327cdc0],[12743,58,54,8895,46,42,38,30,1092,22,18,2064,10,6,2,436,583,832,13,715,1920,61,1608],[]),
(0x1020f013800c701f00ff87fc7fcffbffff000000000,[0x6c6137c96a625c0,0x5a5a08458e7c940,0x38443300b344480,0x5b9338c1aa649e0,0x2988019c5244c20,0x625a68454e5be40,0x6b1ca93d315ce00,0x5aa4f8a5c769980,0x6b9f1649305cd40,0x388911ccc809400,0x4d073148310401],[8779,8775,54,50,46,42,38,26,2,6,324,18,14,2060,712,1920,2328,65,2200,61,1952,73,2372,69,964,1856,2316,57],[0x2728c1ee6b16a4a0e62906208000660e40]),
(0x100f101e0001f030e0ff87fc7fcffbffff000000000,[0x63e534adaa74600,0x88f3444d218080,0x810338893348a0,0x5b12f929d1801a0,0x6b1c97ca305cd40,0x6292f5c23271da0,0x5aa4c4c600685c0,0x924500d113cc40,0x4d073148310401],[8779,8775,54,50,46,42,38,30,22,14,6,2,328,1940,832,2076,2304,2188,1096,2332,2176,1932,580,5307,57],[0x2728c1ee6b16a49cc520c4102000860e01]),
(0x101e10170008f021e0ff87fc7fcffbffff000000000,[0x6be538c1c962960,0x88f224d0519800,0x4b1c08454d5be40,0x38468100d32c480,0x7422f6b17354920,0x92d2c54601701a0,0x541f25b1a471520,0x38268088a3244c0,0x10467980a8248c0,0x4d073148310401],[8779,8775,54,50,46,42,38,22,18,832,2064,10,6,2,456,1936,2304,2176,1948,964,2080,2368,1096,5307,57],[0x2728c1ee6b16a4a0e520c4101800a60e01]),
(0x6001ec10001f001fe07f87fc7fcffbffff000000000,[0x2a2233105209c00,0x6add17b21354920,0x3949308c0234500,0x188f1304b322000,0x4a98d5c241701e0,0x300a888c3311c80,0x398b120c530a000,0x52e504c5e6611a0,0x29c3204c8240cc0],[327,12875,1084,50,46,42,38,1732,1080,16583,26,22,18,10,6,2,58,1952,61,964,2320],[])]

set_option maxRecDepth 9999 in
private def da_19_2 : Ds := [
(0x5001f00f0010f03e00ff87fc7fcffbffff000000000,[0x735908c9eb54d20,0x102640a0e3344a0,0x394120cd0230c80,0x4ae0e549e5611a0,0x5aa304bda170180,0x62df2735514ce00,0x7356964233549e0,0x649e88456e53520,0x6b1f25ba3354120,0x4d073148310401],[12875,12871,54,50,46,42,38,26,22,18,10,6,2,960,2064,444,1920,1864,1860,57],[0x2728c1ee6b16a4a0e62906208000c60f00]),
(0x58301000f01f000fe03f87fc7fcffbffff000000000,[0x2a24321c5109800,0x114201991224ce0,0x28cf2118930a000,0x6c2327317353d20,0x1a25331c4509000,0x41880394531c420,0x4a9708c9e569180],[459,12871,58,1080,16715,30,1948,50,46,42,38,22,18,10,6,2,2192,840],[]),
(0x580e1000f01f0031e0c787fc7fcffbffff000000000,[0x8c1339a4411500,0x10cd2284f301100,0x62dd27b53354600,0x535f374a3062560,0x4187111e6128080,0x6b1ea74a335c120,0x4ae016284f93400,0x46611cb244c80,0x6b2307c9d34ad40,0x31d01214531c400],[587,12871,58,824,22,18,1936,16843,50,46,42,38,30,10,6,2,448,2048,65,1736,1988,61,1096,2104],[]),
(0x5801f00f0010f03e00f807fc7fcffbffff000000000,[0x1882504c9133ce0,0x320832cc0714820,0x531d37ca296c160,0x7b94d4c60158180,0x10c2704d0e23ca0,0x18826400b13cc80,0x6c2327317353d20,0x5b12d542257c9c0,0x6b2115a9f274d20],[12871,58,8895,50,46,42,38,26,22,18,960,2064,10,6,2,440,715,1920,2104,61,65,2208,1732,2120],[]),
(0x5c20100f0010f01fe07f83fc7fcffbffff000000000,[0x188b12490709800,0x3225308864380a0,0x40467100d32c480,0x398b220c530a000,0x184b124c0611d00,0x8cd320a48380a0],[331,12871,1084,54,1824,1076,46,42,38,26,22,18,20683,1608,10,6,2,57,711,2176,65,456,1952,61,29],[0x2538c16a4b9ac7a0e62906208000c4020f,0x2538c16a4b9ac798a41a0e208000640217,0x2538c16a4b9ac7a0e62902018800840233,0x2538c16a4b9ac7990520c4101c00a40271]),
(0x5c301000f01f000fe03f81fc7fcffbffff000000000,[0x2a24321c5109800,0x1a2473082524c00,0x188c409e4804ca0,0x6ba309bd875a140,0x414e3310530c400,0x4b330c4722240,0x8902ce471a020,0x29c511926030500],[459,12871,58,54,1076,30,46,42,38,1948,20811,22,18,10,6,2,2192,61,840],[]),
(0x5c0e1000f01f0031e0c7863c7fcffbffff000000000,[0x10cc02c893404e0,0x120d228c33010e0,0x6b92b7c60461540,0x41c5104c83348a0,0x6bdca8cd2659180,0x188f04164409800,0x10cb23050404ce0,0x418e0290530c460,0x104f040e6601640],[587,12871,58,54,820,1944,46,42,38,30,1092,18,22,10,6,2,2048,1936,20939,61,1984,25,1608],[]),
(0x5c01f00f0010f03e00f807c07fcffbffff000000000,[0x1826d105c779a20,0x18026110ed2b900,0x218120cd03388a0,0x7b9a28cc0c0ac60,0x6a5ca7c60160960,0x86f0cda78a1c0,0x7460a7b52060960,0x806d14e2571de0,0x62d2d542327cdc0],[12871,58,54,8895,46,42,38,26,22,18,960,2064,10,6,2,436,2100,61,715,1920,13,1092,2120],[]),
(0x43e0100f0010f03fe0ff87fc3fc7f9feff000000000,[0x188b12490709800,0x4ad4e646086cde0,0x29c232185344800,0x11865920e024c20],[331,12871,1072,58,54,1992,1068,38,1060,42,46,1568,24779,22,456,10,6],[]),
(0x47e0100f0010f03fe0ff83fc3fc7f9feff000000000,[0x188b12490709800,0x629696c6137a1c0,0x29c93004c392040,0x1c900310f328440],[331,12871,1076,58,1992,1072,42,38,1060,46,50,1696,452,456,22,2,200],[]),
(0x4fe0100f0010f03fe07f83fc3fc7f9feff000000000,[0x188b12490709800,0x72d33535908bd00,0x29c93004c392040,0x806620a532a0e0],[331,12871,1080,50,46,42,38,1696,1060,54,1992,452,33,2208,1824,456,6,2,10],[]),
(0x5fe0100f0010f01fe07f83fc3fc7f9feff000000000,[0x188b12490709800,0x72df3535898c100,0x29c93004c392040,0x40467100d32c480],[331,12871,1084,54,50,46,42,1824,1064,38,33,452,2208,58,1952,456,10,6,2],[]),
(0x4c01f8070018f031e0f807c07fcffbffff000000000,[0x408932c4c708060,0x10cd12051339400,0x5b2117a9b274d20,0x188b1220f309800,0x188cd2c48809c00,0x62d335423273da0,0x3208129c5304860,0x5a9d26b2137c520,0x63a518352f5cd40],[583,16971,62,828,22,2068,16839,54,46,42,38,18,30,10,6,2,436,1792,2064,57,1604,2120,73,8891,1092],[]),
(0x41c1f8070018f031e0ff87fc7fcf83e1f0000000000,[0x8ca73449300900,0x8806c105674a140,0x8a3300d475a120,0x188c92c48809c00,0x1a0d1208050cce0,0x635f1839534c960],[583,62,828,2072,54,50,42,38,30,22,18,2064,16839,10,6,2,420,8879,13,1092,2084,1412,45,715,25,2120],[])]

set_option maxRecDepth 9999 in
private def da_19_3 : Ds := [
(0x2020ec13800f8018e06387fc7fcffbffff000000000,[0x6c2534be2a63960,0x39623310530c800,0x52d3093e2e68d80,0x292664484f3b860,0x625c67c54d5c240,0x9cc3008b324500,0x6ca117317353d20,0x1a240990cf2b8e0,0x52d2f8ba1269980,0x44c822c06e0bc00],[8779,12871,58,1080,1952,50,46,42,38,26,18,14,6,2,712,2048,2316,324,1932,2328,2200,2248,968,73,1728,2176],[]),
(0x201e0c170010f011e04787fc7fcffbffff000000000,[0x10cd22c5070cc00,0x3150324c0f13820,0x4bd4d7424559180,0x6356f5425174d20,0x5a550945c1601a0,0x62dd17b55094d20,0x5a9f3745896c240,0x88b1248ee02060],[8779,12871,58,1080,1952,50,46,42,38,22,18,10,6,2,456,2064,2304,2360,61,2076,73,1936,711,828,1096,1732],[]),
(0xc20f813800c7018e07c03e07fcffbffff000000000,[0x400450bcce1b480,0x5b1d1849b353d20,0x31c440c8112cc60,0x1e63118a144480,0x5ba40635508bd20,0x190e034d050c840,0x105069c4ae034e0,0x5a98f8c1336c9c0,0x5aa117a5c36c980,0x28e60920f033c80,0x5b6534b99053e20,0x44c2503c4d1b880,0x5c22f749b353120,0x83d434a24e234a0],[12875,12871,62,54,46,42,38,26,18,14,700,2060,6,2,308,1792,715,65,2328,2200,1824,2080,324,2120],[]),
(0xc1e18170008f011e087843c7fcffbffff000000000,[0x10cd22c5070cc00,0x83dd26a58551160,0x2a2673102f14060,0x31507234500bc00,0x62e117b64e54d20,0x299a37227023ce0,0x4aa137c64e63560,0x218a099c4d1b900,0x735e784c8a2acc0,0x92d834a84f04220],[12875,12871,62,54,46,42,38,22,18,828,2064,820,10,6,2,1808,25,2364,715,1820,73,65,452,8899,2248],[0x2728bdcd6416a4a0e62906208000e60e0f]),
(0x1801f80f0010f02000f807fc7fcffbffff000000000,[0x1a1f301825110e0,0x5b60e645f34c940,0x5a9c46c9ec4c600,0x5aa00645f24b5c0,0xc53398857a020,0x40467100d32c480,0x308af1851321c00],[319,12875,2248,956,26,22,18,50,46,42,38,1724,12479,10,6,2,444,2176,8899,1732],[]),
(0x1820f813800c7018007c07fc7fcffbffff000000000,[0x9048299e71cc00,0x219e728c500a000,0x6422f9397353520,0x4a4120733bcc0,0x5a5c36c9ec84540,0x190a131c5344800,0x215e744c030c040,0x4cf3b87344440,0x3d073148310401,0x626006c5ea74960],[447,12875,316,6,2,50,46,42,38,26,18,14,700,12607,711,2176,2328,2120,9,2316,69,964,1860,29],[]),
(0x2410f4047810001fe0dc05e07fcffbffff000000000,[0x2220728c5209800,0x188272140834e00,0x63a309357353d20,0x16073226310480,0x2220628c5109c00,0x410e628c530c400,0x5a5d153640641e0,0x2926640c520c400,0x5b1f08b9524cda0,0x62d2f845c550da0],[323,12875,704,18,14,1952,46,42,38,708,6,2,16579,2316,715,2188,1792,2360,1084,1600],[]),
(0x180f181e0001f000e0c387fc7fcffbffff000000000,[0x3202713c13190a0,0x11e250a0931c800,0x5b58f9395384520,0x38cd3289e020500,0x5a54e93e3061da0,0x5b1534b612745e0,0x41a43394530c000,0x6b1f27460b4cd40,0x5a92e94600605a0],[12735,12875,572,14,50,46,42,38,711,30,1084,22,6,2,575,2188,2120,2332,832,1860,2308,568,1736,2180,580,2068,25],[]),
(0x181e18170008f001e08787fc7fcffbffff000000000,[0x10cd22c5070cc00,0x5b62f6415274d20,0x5a9f24c60e69d80,0x414e3310530bc00,0x4aa117b9a559180,0x5b1f16c9d054d20,0x63a5353e305a5a0,0x5a630549c1609a0,0x38468100d32c480,0x3982e1bc0824ca0],[12875,12871,50,46,42,38,22,18,10,6,2,832,2064,824,1808,715,2204,2080,1084,61,1948,952,2176,2120,25,1732,956,57,964],[0x2728c1ee6b16a4a0e520c4101801014071]),
(0x24067400f810001fe0f807307fcffbffff000000000,[0x1c10511c9209800,0x394700989312000,0x2c10321c5109800,0x62d534b6507ba20,0x40e20388922ccc0,0x80902b8ed1cc40,0x52d826ca114bdc0,0x1c1002ccc720820,0x4aa0f5c5c7619a0],[323,12875,960,26,1952,46,42,38,18,708,10,2,16579,2328,715,2200,2312,1084,61,1600],[]),
(0x240f14047810001fe0dc061c7fcffbffff000000000,[0x388921c10609400,0x4a6110e81ce00,0x5b6507b13374540,0x105103b87334800,0x96073226010c80,0x5ba207c24d4b140,0x2220628c5109c00,0x41073148310401,0x4b6437c22c5b940],[323,12875,960,46,42,38,1600,18,14,708,6,2,2304,1792,2188,16579,1084,1952,2332],[]),
(0x241e1400f810001fe0f8043c7fcffbffff000000000,[0x308704048704ca0,0x41073148310401,0x62d534b6507ba20,0x3a21330c4509000,0x312603a203088a0,0x5ba217c24c4b540,0x40467100d32c880],[323,12875,2248,1084,1600,46,42,38,1092,26,22,18,10,6,2,1792,964,2084,2304,1992],[]),
(0x4c01f80f0010f021e0f807c07fcffbffff000000000,[0x398120cc83408a0,0x29da3218500bc00,0x1882704c8e334a0,0x62db2729f14ce00,0x5a5f1829b2611c0,0x414e3310530c800,0x5c22f749b353120,0x8066408f124ca0,0x63a517b57354120,0x62db374a304bd40,0x62d335422f6c9c0,0x53e326c1804b960,0x4ba518354f61160],[16971,62,8899,54,436,10,6,2,1792,26,22,18,956,46,42,38,1852,2064,65,2100,57,711,2336,1096,1604],[])]

set_option maxRecDepth 9999 in
private def da_19_4 : Ds := [
(0x41ce1800f01f003e00ff87fc7fcc7b1f8f000000000,[0x10c932c8c740020,0x120b220c063cc20,0x5266c5c605699c0,0x39a44194530a000,0x184922890604ce0,0x298e0410531c420,0x9060879c6c03440,0x890f3ce4601460,0x10cf04066601240],[587,16967,62,54,50,42,38,804,1432,444,10,6,2,30,18,22,1424,2048,20939,65,1468,2084,45,1096,1860,711,69,13,1476],[]),
(0x41c1f80f0010f021e0ff87fc7fcf83e1f0000000000,[0x188070ccb142cc0,0x20828180e9328a0,0x2147212260304e0,0x5aa214cc0d13860,0x5aa236244e0b400,0x186711016751920,0x104111cd275a140,0x398130c86f410a0,0x635f1839534c960],[16967,62,8899,956,26,22,18,10,6,2,54,50,42,38,420,1468,2064,45,1408,715,2084,65,13,1092,73,2120],[0x233935907b96a4a0e62906208000e43170]),
(0x43ce1800f01f003e00ff87fc63cc7b1f8f000000000,[0x120932c8c009c60,0x5453362cce2b480,0xd28088b023cc0,0x104f044e4619400,0x29a2c24d4849d60,0x10cf04066601240],[587,16967,62,54,46,42,38,804,1560,444,10,6,2,30,18,22,1552,2048,2084,49,2208,1096,1604,25035],[]),
(0x2020ee13800f8018e063831c7fcffbffff000000000,[0x4a9d16ca0363d60,0x38c80299130c840,0x410c728c4e0b400,0x5ba2d63d534c240,0x28d0e24a6669de0,0x6b8c893caa22460,0x98e4100b11cd00,0x2810120ced33840,0x749136bc8a1aca0],[8779,16967,58,54,1076,1952,46,42,38,26,18,14,6,2,712,2048,2316,21,2328,711,2080,73,1932,968,61,2372],[]),
(0x201e0e170010f011e047823c7fcffbffff000000000,[0x10cd22c5070cc00,0x3148344c0d0bc40,0x6a5d283d6461540,0x73e086cc8b330a0,0x8da7400d228880,0x2166e3220768de0,0x310ad9a203789c0,0x40467100d32c880,0x4a98d5ca01789c0],[8779,16967,58,54,1076,1952,46,42,38,22,18,10,6,2,456,2064,2304,2356,61,2076,73,711,1936,828,33,25,1096],[0x2728c1cd63d6a4a0e62906208001260e0f]),
(0x3020e713800f801f0063831c31cffbffff000000000,[0x2023130ef2c080,0x24913195c669d80,0x410c728c4d0b000,0x2226628c4e0b400,0x6b9256225023c60,0x1180309cb324500,0x735485b2727a600,0x4a9d3645b05be40],[12875,62,8899,1084,54,50,42,38,26,18,14,688,2248,6,2,1804,57,2048,711,33,712,21,964,9],[]),
(0x41c1e707001ff03fe0c7863c63cf83e1f0000000000,[0x188932c4c041c20,0x9c4518109244c0,0x8a3300d475a120,0x188c92c48809c00,0xc44f181275a140,0x4661310b228a0,0x310a03a0531c820],[583,62,54,50,816,1816,42,38,30,22,18,10,6,2,420,1808,8879,45,1408,13,715,2120],[]),
(0x1e0e713801ff03fe063831c31c7c1f0f8000000000,[0x40024130ca2a460,0x29073449a661dc0,0x4248a1ac4d0b000,0x102290a26651d60,0x11a6809ca01c480,0x44d2e51562605a0,0x735e884d2c54960,0x5aa604a22e0b040],[16971,62,54,50,8891,42,38,1060,1440,26,18,14,688,6,2,1804,57,1408,715,712,1476],[]),
(0x301e16170000f021e047823c7fcffbffff000000000,[0x10cd22c5070cc00,0x6a5f28398451560,0x292603206e13420,0x2a1e384ced33880,0x314e8234500bc00,0x735f284d2659580,0x40467100d32c880,0x83dc76cc8b328a0],[12875,12867,960,54,1864,46,42,38,22,18,820,10,6,2,711,1808,2204,25,2356,1824,57,33,956,452,1936,29,65],[0x2728c1ee6b16a4a0e520c410180140a071]),
(0x41c1e70f001ff03fe087843c43cf83e1f0000000000,[0x1882804c9132ce0,0x20828180e9328a0,0x31c8d2ce43609c0,0x414e3310530c800,0x8c1114d2851d60,0x1006a0b22449560,0x4ae037a84d8b020,0x54e205a46f0c040,0x2926c399a3921c0,0x2c9e481dc66a180,0x82b1a66589140],[715,62,54,50,42,38,1456,420,10,6,2,1408,26,22,18,944,1828,57,1808,45,21063,1092,2336,73,13,1096,711,69],[0x2519be0b525cd61c620810629001228107,0x2538be0e6b16a49d062906208001248170]),
(0x43ce0e00f01ff03e00f807c063cc7b1f8f000000000,[0x88c02c88344ce0,0x19c3301a4541040,0x8c44380cd448a0,0x8c13909e7721a0,0x214c241c311cc00,0x62d454ce2e33480,0x182671048e43cc0,0x66d189e891dc0],[587,58,54,8895,46,42,38,804,22,18,1552,436,10,6,2,30,61,1920,49,1096,25035,1604],[]),
(0x43c1ee0f001ff021e087843c7c0f83e1f0000000000,[0x525835904e0b400,0x102691856689d80,0x214c23802d43860,0x31e6d291e870e40,0x5885c66a12460,0x4b16f54e03709a0,0x189484cc0b0b220,0x414e3310530c800,0x4b1515c06e13420],[715,58,54,46,42,38,1588,420,10,6,2,1536,26,22,18,948,49,13,61,1956,1936,21063,1992,2336],[]),
(0x7c01e1ef001f003e00f807c043c87a1f0f000000000,[0x525656024d238c0,0x736037904a0a400,0x1804e8cda17a200,0x2992854e4b230e0,0x7ba036cc2c12a20,0x3150324c0714820,0x6c1ea9b92160d60,0x395415a13224cc0],[715,62,58,54,436,2060,46,42,38,26,22,18,932,10,6,2,29,1588,13,49,1552,65,2048,2084],[])]

set_option maxRecDepth 9999 in
private def da_19_5 : Ds := [
(0x2420f40878060033e0bc03e07fcffbffff000000000,[0x21a021942744800,0x1041339a0819480,0x447216061cd00,0x5b1f09353154dc0,0x3a045080d01cc80,0x52db24ba30601e0,0x390c828c530c800,0x9613018e410d00,0x5460f4c9a359180,0x21a02194113a020],[451,12875,46,42,38,22,828,16707,1940,14,6,2,312,2316,576,1792,57,715,2228,1732,1668,968,1600],[]),
(0x24067400f80c0027e0f807307fcffbffff000000000,[0x18826048ae440e0,0x29e061810124c40,0x398441c433448a0,0x5b1534b6507ba20,0x290c23c06804420,0x40c930044729a00,0x52d826ca114bdc0,0x29a0009d1319040,0x41a0011c232cc80,0x264c444e67a961],[451,12875,46,42,38,26,956,16707,1944,18,10,2,708,1792,2312,1600,57,1088],[]),
(0x24271410780c0027e07c031c7fcffbffff000000000,[0x1046e2490601e00,0x290303087341c00,0x1443404f3240c0,0x62d534b6507ba20,0x80d03887244ca0,0x290e11c0c204d00,0x5a5a064a1173d40,0x41073148310401],[451,12875,46,42,38,26,956,16707,1944,18,14,6,2,708,2304,1600,1792],[]),
(0x2410f40478038038e0dc05e07fcffbffff000000000,[0x1603110c13cd00,0x29032144d341c60,0x63a307ad33549a0,0x388931c0a809800,0x10070285043ccc0,0x52dd14b65078180,0x52db34ca1163dc0,0x410e628c530c400,0x404c4008f31c0a0,0x398931c0a010500,0x4a96063e11749a0],[579,12875,46,42,38,18,14,700,1932,16835,6,2,308,1664,312,1792,1600,2204,53,712,1728,2208,1088,1092],[]),
(0x243314078800703f00c3819c7fcffbffff000000000,[0x314821c9100b800,0x3202714013190a0,0x29c330404331100,0x18470947244c80,0x3922540c530b400,0x5b1f09355374520,0x2924730c530b800,0x53a257c24c5b520,0x536537c22e62560,0x2146031d1314020,0x5ba2d941ec4cd40],[579,12875,16835,46,42,38,30,22,14,6,2,316,1920,1092,2324,53,840,1812,2204,57,1692,1600,69,2228,2360,61,2312],[]),
(0x2810f30478038038e0bc06e06e0ffbffff000000000,[0x1603110c13cd00,0x214520c4c744c60,0x1040434cec1b4a0,0x20e51049034c60,0x4a9b163a5078160,0x81133960331040,0x5ba507a9916cd20,0x804533cec1b480,0x414510c8f319880,0x410c728c530c800,0x10667300ad44080],[579,12875,50,42,38,18,14,700,1932,16835,6,2,304,312,1792,1664,53,1472,2352,16967,9,1820,712,1088,2336,8887,1856,2232],[]),
(0x2810f8047310003700bc03fc3fcffbffff000000000,[0x2220728c5209800,0x2904718413440c0,0x214f31811009840,0x2141134ce118900,0x8a0804c8f2b8e0,0x2220628c5109c00,0x410e628c530c400,0x410c728c530c800,0x880884cee33ca0,0x880884c8f3b8c0,0x2a06224c123c4c0,0x20d102a4313c8c0,0x8a0804c6e23ca0],[323,12875,1076,42,38,1472,1072,18,14,708,6,2,2316,2188,1920,1696,9,50,704,715,61,57,29],[0x2728c1ee62d496a0e620ca20800161020f,0x2728c1ee62d496a0e6188a40800181024b,0x2728c1ee62d496a0e62906208001a10278,0x271941cf62d496a0c7188a40800181028b,0x271941cf62d496a0c72906208001a102b8,0x2728c1ee62d496a0e61040520c01c102c3]),
(0x28067800f310003e00e603fc3fcffbffff000000000,[0x1c10511c9209800,0x9c8219413440c0,0x2c10321c5109800,0x31ca32481314500,0x9c021a20534c80,0x188e133cb284c00,0x41073148310401,0x10cf043cb30c800,0x80902bcee1cc40,0x811e51386a0a400,0x392414147134c40,0x80b323d1013860,0x1921302047098a0,0x1a03200a64314e0,0x815e60106e12420,0x80dc6008af22420,0x3a0110c8a330a60,0x3941114c8140cc0],[323,12875,1076,42,38,1472,1072,26,964,18,10,2,2328,2192,715,2200,5,2312,21],[0x233941cd62d497a062298e408001810217,0x2728c1ee62d496a0e62906208001e1023c,0x2728c1ee62d496a0e62906208002210255,0x2519c1af62d49720e5218620800201025c,0x2538c1ed62d49720e51888608002010274,0x2728c1ee62d496a0e629062080024102c3,0x2728c1ee62d496a062080e6290026102c5,0x271941cf62d496a06239820290026102d1,0x2519c1af62d4972062218e5080028102d4]),
(0x280f18047310003700c383fc3fcffbffff000000000,[0x388921c10609400,0x88c3214e884c00,0x194f3308040a200,0x2220628c5109c00,0x41073148310401,0x38a30404b224c60,0x214f0438311ccc0,0x2141134ce118900,0x1903104ce2418a0,0x22121cce509040,0x988f1ce0811400,0x811e530c4e0a400,0x340030b84f2a480],[323,12875,1076,42,38,1472,1072,18,14,708,6,2,2304,2188,715,21,2204,2332,25],[0x2728c1ee62d496a0e628c440800201021b,0x2538c1ed62d49720e62906208001a10287,0x2728c1ee62d496a0e6188a40800281028b,0x271941cf62d496a0e62040311402810299,0x2519c1af62d49720e61040520c01a102b8,0x233941cd62d497a0e4188c1014026102c9]),
(0x281e1800f310003e008783fc3fcffbffff000000000,[0x3942430c5304100,0x41073148310401,0x188ef34a130a000,0x3a21330c4509000,0x414e3310530c400,0x40467100d32c880],[323,12875,2248,1076,1472,42,38,1072,26,22,18,964,10,6,2,1920,1736,715,61,13,2304,57],[0x233941cd62d497a0a4198e208001a10217,0x2329c1ae62d497a0e2080a419801a10271]),
(0x401e4143818c00e605e07c07fcffbffff000000000,[0x21513344271c840,0x214270485034d00,0x531726be0e4ce20,0x5a54f845d2611a0,0x114e620c3144c00,0x645c983d7254da0,0x5c5d06364f4cd40,0x5a5807c1d2545a0,0x16673105018500,0x418070c8732b880,0x4c64d541e459580,0x4d073148310401],[8779,8775,46,42,38,18,712,10,1672,452,2,1792,192,2064,1928,2192,707,1824,2320,2048,65,704,1948,2184,1096,1816,964,2204,49,840,5299],[0x2138c9cf6a92c598a43a06208002070610]),
(0x40c64113812c01a607606707fcffbffff000000000,[0x188c82c8133c480,0x5b20f53a3393520,0x5262e5c9a263e00,0x38e05308930c400,0x188d32c83141c80,0x298020c4933b460,0x5ba2a649af84d20,0x4ad867454f849a0,0x6364f83a2b4cd40,0x5264d5c1e7645c0,0x3107014ce809400,0x5a9338b9b27c180,0x4d073148310401],[8779,8775,46,42,38,10,456,2,1664,184,192,1824,1928,707,2076,2320,2184,1792,69,2200,1940,1808,568,2196,2312,2072,65,2240,1096,1688,960,2120,836,692,49,5299],[0x2138c9cf6a92c599072906208002870680])]

set_option maxRecDepth 9999 in
private def da_19_6 : Ds := [
(0x41e04143818c00e605e043c7fcffbffff000000000,[0x10c070c51224ca0,0x62e2e541f393520,0x4c1e06297173640,0x18a32045044ce0,0x5b1335364e7c220,0x40dc5988120bcc0,0x38da8988d123ca0,0x5a9826c9f04ba20,0x63e0a5ba334b640,0x4d073148310401],[8779,8775,46,42,38,18,708,10,456,1680,2,1792,192,1928,2064,2184,2304,1824,707,1692,57,1816,2312,73,2368,1096,65,1976,2248,1724,2072,1588,2048,49],[]),
(0x42b04138810701f0063829c7fcffbffff000000000,[0x31c440c0112cc60,0x532534b570745e0,0x29c040887244cc0,0x54a2e4be0160160,0x5a54f845d269d80,0x222021ccad3b8c0,0x649ab7455383d20,0x100ef3222399420,0x645c95b653541e0,0x4ad869354f83a20,0x28cc13cc0444040,0x40de59904d0b800,0x19260820ad3b8c0],[8779,8775,46,42,38,14,568,1804,6,2,328,316,1676,1920,707,2076,65,2176,1824,2324,2072,1952,69,1812,2204,2304,964,2200,73,1864,2332,712,832,1080,5299],[]),
(0x42e04113812c01a6076023c7fcffbffff000000000,[0x10c060c5123cca0,0x5ba335364983d80,0x10c33045072c8c0,0x4c1e06297173640,0x8103248ce3cc40,0x5b1335364e7c220,0x8073140a7248c0,0x4a9826ca307b960,0x315072442d1cc40,0x541e762d2d93a20,0x5a9338b9b27c180,0x4d073148310401],[8779,8775,46,42,38,10,456,2,184,1792,192,1696,1928,707,2304,2076,1688,2184,1808,836,2312,1684,1824,1076,2048,960,1680,708,1600,49],[0x21194dae7a92c591073146208002670680]),
(0x410e419881e0003e03385e07fcffbffff000000000,[0x20c460c8132c100,0x5b22e7c14d94d20,0x46d21e0511a60,0x5a54f83a3268d80,0x1950131053048e0,0x3222329c530bc00,0x526126c5c058580,0x5c1f1729934c9a0,0x4d073148310401],[8779,8775,46,42,38,22,840,14,568,1804,6,2,1664,320,1940,2060,707,2316,1692,2176,1952,584,53,73,69,2368,952,2052,9,1080,49,5299],[]),
(0x4066403c80f0021e0e187307fcffbffff000000000,[0x18828048933c0c0,0x5b1b253a2f84d20,0x536407452c5be00,0x39873144b20a000,0x188a8240d30b800,0x5c1ed9313353a20,0x31c822c80f44c60,0x4a82446d3ccc0,0x41c22048b334460,0x4a9887456f93600,0x4d073148310401],[8779,8775,46,42,38,26,968,18,1680,696,10,2,1800,448,1944,2048,2312,2200,65,707,1936,69,2056,2176,73,180,1092,1664,5299,1088,49,13],[0x213945ee6a92c5a062080a439802470700]),
(0x4158407881e0003e0c3854c7fcffbffff000000000,[0x5b1b2541f38b920,0x810311c9134ca0,0x22070987324840,0x5a64d541e0645c0,0x5b133549b17c1c0,0x4a9887456d941e0,0x63a295b65054de0,0x525868ba4d7c160,0x80f3148b1220c0,0x645c95b65353e00,0x18668200a2340e0,0x41a249964703c20,0x52db263e0e8cd20,0x4d073148310401,0x4c14e8c9a160160],[8779,8775,46,42,38,2,200,1692,964,1816,828,2048,1952,707,2320,1940,2184,1804,2328,2176,1092,69,2208,1812,1672,1948,576,2336,692,2304,2204,324,1808,448,49,5299,1096],[0x21194dae7a92c59844014233a002270601]),
(0x4170407881e0003e0c3851c7fcffbffff000000000,[0x629d34c56d941e0,0x10e2509113040e0,0xa21301e4389040,0x4c14e8c9a160160,0x19a07214530b800,0x4ba2362d5283da0,0x216071cc0d0b840,0x641e95c5d254da0,0x52db263e0e8cd20,0x4d073148310401],[8779,8775,46,42,38,14,568,1804,6,2,328,320,1676,2048,1952,2176,1816,61,2060,1812,1948,1988,1684,828,1596,2304,49,1944,1096],[]),
(0x41704078819800ce0c3851c7fcffbffff000000000,[0x629d34c56d941e0,0x445320f21cc80,0x104921c4d341c00,0x11a330164881c20,0x8a54d941e160160,0x63e0e9357354520,0x5be138b9a954980,0x104921c11331400,0x4ba2383d926ad40,0x104911c8f341800,0x4a98f8b8f26c160,0x5a9806ca0f8b920,0x4d073148310401],[8779,8775,46,42,38,14,568,1804,6,2,328,320,1676,2048,1952,2176,1816,1692,2068,65,2100,1096,2328,2304,1812,2072,1932,1948,832,964,1600,49],[0x21194dae7a92c594c72040312001870601]),
(0x4330407881e0003e0c3819c7fcffbffff000000000,[0x89133c8802c4c0,0x11e050a0931c400,0x5313383db174960,0x20868080d32c0e0,0x5460f4c9a160160,0x807124ce541840,0x549a062e0f4ba20,0x636534ba307a960,0x645cb83d534c9a0,0x549a58b92b641e0,0x4d073148310401],[8779,8775,46,42,38,30,1092,22,1812,840,1692,14,6,2,320,2304,2060,1940,2176,707,1804,2204,69,2048,576,2324,5299,49,65],[0x213945ee6a92c58c410148732001e70601]),
(0x6618041078138018e07c04fc4fcffbffff000000000,[0x19e482185109400,0x2044691c0544c60,0x20c4829e4604c20,0x832696c5c751960,0x88931940641e40,0x6a56f84947619c0,0x104f23387344000,0x214d23bc131c500],[459,12871,50,944,26,42,38,20811,1688,18,14,6,2,2188,700,57,1932,2048,53,61,1480,1856],[]),
(0x61c8041078138018e07c07fc7fcdfb7fbf000000000,[0x21a4828c5109c00,0x104f31a080348a0,0x5aa2e4c1e664da0,0x28028208f31c8c0,0x388901c8c809400,0x6a56f84947619c0],[331,12871,812,50,1736,808,804,960,18,14,42,38,6,2,1432,2240,1932,968,2204],[])]

set_option maxRecDepth 9999 in
private def da_19_7 : Ds := [
(0x63c8041078138018e07c07fc6fcdfb7fbf000000000,[0x21a4828c5109c00,0x1148608d123cc00,0x49073148310401,0x62a134bcce8b560,0x4f391883120a0,0x641e66cd6953a20],[331,12871,816,42,38,1432,804,960,18,14,46,6,2,2188,2048,832],[]),
(0x67c8041078138018e07c06fc6fcdfb7fbf000000000,[0x21a4828c5109c00,0x1148608d123cc00,0x49073148310401,0x2850411a401cce0,0x531b04accf9ba20,0x388901c8c809400],[331,12871,820,46,42,38,1560,804,50,18,14,700,6,2,9,2048,711],[]),
(0x66006403c80f0021e0e187f07f0ffbffff000000000,[0x398a8244520bc00,0x1864029d0434c40,0x80d33c0a81c440,0x6b20f8cd2050560,0x40c9329c40904c0,0x39873120b209000,0x80e8340b114c60,0x18826048e82c080,0xa2408cd03cd00,0x20b1240e398820,0x8b50f8312158140,0xa0b02446799800,0x209e3338ea2a640,0x8d0414cc03c0a0],[459,12871,50,176,2,42,38,20811,1664,26,18,10,448,1936,2056,1096,1944,2208,2200,1480],[]),
(0x6600e407881e0003e0c387e07e0ffbffff000000000,[0x3a0c02c4720bc40,0x3202714813190a0,0x41c130c84430ca0,0x11e050a0931c400,0x3110538c530c800,0x832696c5c150960,0x418931945209c00,0x20cc22c1130b800,0x19032139132c0c0,0x90de43b90a2a4c0],[587,12871,50,42,38,30,22,14,6,2,304,20939,1664,576,2204,1940,61,2060,1948,57,568,69,1812,1840,1480,1724,1988,2184,1992],[]),
(0x61e00403c80f0021e0e187fc7fc7f9feff000000000,[0x398a8244520bc00,0x20ca03845234d00,0x49073148310401,0x4aa0f5c5d3621a0,0x28093104e3448c0,0x10c802c0ce0c900],[331,12871,1068,50,1736,1064,1060,448,10,26,18,2,1936,1944],[]),
(0x63e00403c80f0021e0e187fc3fc7f9feff000000000,[0x398a8244520bc00,0x2805320466920e0,0x62d3383d0d8b940,0x49073148310401,0x288e61a24104c80,0x40e250083034ce0],[331,12871,1072,42,38,1440,1060,448,10,26,18,46,2,2048,2056,1088],[]),
(0x67e00403c80f0021e0e183fc3fc7f9feff000000000,[0x398a8244520bc00,0x3811324822198a0,0x49073148310401,0x18880314f392020,0x4e33409192040,0x5a5486360e8be60],[331,12871,1076,46,42,38,1568,1060,50,26,956,18,21,10,2,13,711,29],[]),
(0x40f040b88138018e0a3861c7fcffbffff000000000,[0x63e137454d5a640,0x104b0244f332000,0x525f26ba2359180,0x104b22411339800,0x104912c8d301d00,0x52d337c18d93a20,0x5460f4c9a160160,0x636538b9497c160,0x44534d1024460,0x5a9806ca0f8b920,0x4d073148310401],[8779,8775,46,42,38,18,14,696,1804,6,2,328,320,1676,2048,65,1952,1820,2104,69,1864,2100,2180,73,2364,2304,1092,960,1604,49,1096],[0x2138c9cf6a92c59cc5104041a001670601]),
(0x436040f08170011e087813c7fcffbffff000000000,[0x91034ce519020,0x5a9a064a2f83920,0x3082800cf32c880,0x5ba3353e096c980,0x63e1353a325a5a0,0x4082700cd32c480,0x63a334adf0549a0,0x6364f7453354160,0x5460f4c9a160160,0x5312d93a265be00,0x4d073148310401],[8779,8775,46,42,38,18,696,1808,10,6,2,456,448,1680,2048,1952,2304,57,1820,2176,61,707,53,1944,13,960,2100,1092,840,73,2360,5299,49],[0x2138c9cf6a92c59cc520c4102001c70601]),
(0x410f404780b8028e0dc05e07fcffbffff000000000,[0x29032144d341c60,0x1950131053048e0,0x5b13353a30935e0,0x30823400b3240e0,0x5b14e8c1ed94d20,0x5c9a3629f08b920,0x525b2741e160160,0x9a67100b023860,0x5b13353e116c9c0,0x1a1c72145209800,0x62df0536514cdc0,0x62dcf8453353640,0x5c5c86ca0f53120,0x5b1b253a3383d20,0x4d073148310401],[8779,12871,46,42,38,18,14,712,6,2,1664,312,700,1792,1932,2080,2316,707,73,1692,2360,1816,840,2228,2336,956,2368,49],[0x21194dae7a92c5a0c72906208001a70700]),
(0x610f404780b8028e0dc05e05e0ffbffff000000000,[0x290510c8f319900,0x5a9f34c22e649a0,0x4b9926c1e158140,0x19c812b0d113c00,0x105a561a6e3c000,0x105a6621d381c00,0x6361171d6048940,0x826871e0c33440,0x414c120c13148e0,0x5b64c7460f54d20,0x3cc040bc4d1b0a0,0x52d896ca6e7c220],[12875,12871,50,42,38,18,14,6,2,304,1664,700,312,707,1932,1792,2224,1816,1692,2368,9,1852,53,712,2208,715,2372,65],[]),
(0xc10f404780b8028e09c05e07fcffbffff000000000,[0x104ae240f332000,0x5b1b34c9d153e00,0x525f08c9a458d80,0x2910638c530c400,0x308b02391309c00,0x118b02390708c00,0x53e07645cb6c920,0x290520c4c744c60,0x118e50047343880,0x310a11a05204ce0,0x62dd26c61353d20,0x100f029a6408d00,0x6364e8c1f352d20],[12875,12871,46,42,38,18,14,6,2,308,1664,700,707,1932,1092,2080,1976,1816,1948,1820,840,1728,53,9,715,964],[0x1af845d29b16a49d062906208001412107,0x2119be4d7316a49d061040520c01448078]),
(0x6401e40f08170011e08787c07fcffbffff000000000,[0x10cd12c1070cc00,0x3126e41de328a40,0x184f13350511000,0x63e126ad5174d20,0x414e3310530c800,0x12065004f134c80,0x63a336ca095bd40,0x525d15be1269180,0x629337464d5c1e0,0x1844404cf1340a0,0x5b1b28b9f354120,0x31c4e1c8132a080,0x4d073148310401],[12871,12867,46,42,38,22,18,828,1936,10,6,2,436,1664,715,824,1808,2076,1972,1952,57,53,73,1092,1720,1988,1608,49,25,960,1992],[0x1f1836727316a49cc2080a41a00140c071])]

set_option maxRecDepth 9999 in
private def da_19_8 : Ds := [
(0x660304087810701f00bc079c79cffbffff000000000,[0x3124728c510a000,0x39843911012cc00,0x8872418e404ca0,0x6b22e84d2351160,0x8a4098f21cd00,0x4124138cd3008a0,0x192678c10c334a0,0x21a67194510c000,0x52df04ba206c980,0x3124828c5009c00,0x290110cd0231c60,0x921c579c4a0a400,0x20cc12cc10144e0,0x218a81cc313c040],[459,12871,50,560,14,42,38,20811,1676,22,6,2,316,2208,840,2196,1856,2068],[]),
(0x6600e40b88138018e0a387e07e0ffbffff000000000,[0x20640288e344cc0,0x104b12411331c00,0x6352e8c1e050560,0x6c669641e250560,0x9a63100f0444a0,0x19432110c044ce0,0x4148619c530c800,0x9843400f12cc80,0x104c404cf0444a0,0x2c84f3390724c60,0x3910e30242184a0,0x5101cce431440,0x8268844ed130c0],[587,12871,50,304,6,2,1664,42,38,18,14,696,700,1804,1932,20939,2076,57,2104,9,1092,1480,324,2072],[]),
(0x6601e40f08170011e08787c07c0ffbffff000000000,[0x188100cd86895a0,0x214120cd0230ce0,0x380651049334100,0x189a7622130c400,0x2044600cac3b500,0x6260f6c5c050560,0x835838cc0b12820,0x1883004d8769a20,0x414e3310530c800,0x1046c03e0669620,0x1040c1ba25819a0,0x1002498cac434c0],[12871,12867,50,42,38,22,18,828,1936,10,6,2,432,715,824,1664,1808,1968,2076,61,53,960,1952,1988,13,1724,25,45,73,1992],[]),
(0x61c8040b88138018e0a387fc7fcdfb7fbf000000000,[0x408911c8c709400,0x2888719a4104d00,0x5aa2e4c1e664da0,0x11107094131c8c0,0x388901c8c809400],[331,12871,812,50,1736,808,804,960,18,14,42,38,6,2,1432,1932,328,832],[]),
(0x63c8040b88138018e0a387fc6fcdfb7fbf000000000,[0x408911c8c709400,0x114080c8c41cce0,0x5b13383ccd8b940,0x288803851319a40,0x384c8100b324060],[331,12871,816,42,38,1432,804,960,18,14,46,6,2,2176,1736,2236,2048,328,1560],[]),
(0x67c8040b88138018e0a386fc6fcdfb7fbf000000000,[0x408911c8c709400,0x114080c8c41cce0,0x290f230c530a000,0x532708b8cd5bd20,0x5b553624cf8ba00],[331,12871,820,46,42,38,1560,804,50,18,14,700,21,6,2,1932,328,1688,711,57,2240],[]),
(0x61e00400f80f0021e0f807fc7fc7f9feff000000000,[0x98643c91311400,0x49073148310401,0x5a62e541f36a180,0x21c5300c2534900],[331,12871,2116,1068,1736,50,1064,26,22,18,956,1936,10,6,2,1060,1092,2240,1792,1856,53],[]),
(0x63e00400f80f0021e0f807fc3fc7f9feff000000000,[0x104b344860390c0,0x4b16e8c1f3521a0,0x49073148310401,0x1067241cc321400],[331,12871,2116,1072,1736,1068,1568,38,1060,1312,46,448,10,6,2,42,26,22,18,1936,964,1792,2240,9267],[]),
(0x67e00400f80f0021e0f803fc3fc7f9feff000000000,[0x288c03849244c60,0x49073148310401,0x4b16f845d36a140,0x3990414a6128c00],[331,12871,2116,1076,1696,1072,50,42,38,1060,46,26,22,18,956,1936,10,6,2,13,2048,1092,1792,57,1856],[]),
(0x810f304780b8028e0bc06e06e0ffbffff000000000,[0x214520c4c744c60,0x102680986d2b080,0x4b592741e150160,0x105a861e1333800,0x100b03b10408cc0,0x8270119c56a180,0x41487198530c800,0x5be11649cd54d20,0x52d936c60e93d20,0x1a1e68c8ea2a480],[8779,12867,50,42,38,18,14,712,6,2,1792,304,1932,700,711,1664,2352,1820,2316,73,312,21,9,53,2080,25],[]),
(0x80f1304780b8028e0c386e06e0ffbffff000000000,[0x104902c8d301d00,0x11804404703cca0,0x525916c9c07c160,0x5b62c541f393920,0x5a562272140c0,0x41c801943114cc0,0x1064581a6d43000,0x10468348ac034e0,0x380453050c23460,0xa4d09a6782180,0x5b6307b25353920],[8779,12867,50,42,38,18,14,696,1804,6,2,304,700,1932,2304,711,1664,73,1816,2332,9,2080,1088,2364,1968,1856,1688,824,1860,2248],[]),
(0xcf1604780b8028e0dc06e07fcffb0f87000000000,[0x88d204da4815c0,0x334901b84a0a400,0x291474a1f389860,0x300430a4ee234a0,0x105c869e1334800,0x6b932541f359980,0x20de289a6a2a4e0,0x62a507a5b15cdc0,0x2146f3466849d40,0x4082404cd01c8a0,0x5aa46625cf845a0],[12875,12867,54,46,38,18,14,676,1292,6,2,308,700,711,1792,1932,1972,57,1948,2080,41,2084,1304,1864,2364,2372,2368],[]),
(0x610f604780b8028e0dc04e05e0ffbffff000000000,[0x104ad240f332000,0x4b9926c1e158140,0x80b02350730c40,0x214520c4d319d00,0x39586190510bc00,0x105c869e1333000,0x52db1749904cde0,0x1a1c72145209800,0x414c120c13148e0,0x6360f71d6048940,0x2910638c530c400,0x308b02351301c20,0x381e80886d2b080],[12875,12867,42,38,18,14,700,1932,6,2,304,1536,312,715,1792,2080,1972,1948,9,73,1692,2360,944,1816,25,948,1976,1604,2368,824],[0x2728c1ee6b16a4a0e62906208002a11107])]

set_option maxRecDepth 9999 in
private def da_19_9 : Ds := [
(0x180f1304780b8020e0c386e06e0ffbffff000000000,[0x2142f144c81cce0,0x48c9105876a200,0x105a861e1334800,0x330901b44f0b800,0x88139198869e00,0x980513ced1b080,0x390c828c530bc00,0x88d304987821a0,0x5a9f04c9d36c580,0x73e1164d464b560],[12875,12867,50,42,38,18,14,696,1804,6,2,304,711,1664,1088,1724,1968,25,1688,2208,1948,9,53,1736,1816,2104,832],[]),
(0x282e130f0800f03e0047843c43cffbffff000000000,[0x298e124d1013460,0x188d22c4f30a000,0x52dd34ca116bd80,0x525916ba5079160,0x315836a2703b880,0x31507230500b800,0x18405120f334480,0x6c267730aa22cc0,0x5b6307b15274d20,0x18265104d13c900,0x5a9f04cd92745a0,0x635d281d6549940],[12875,50,8887,42,38,22,18,816,824,1808,10,6,2,444,1920,707,1680,2352,53,1824,16967,61,1692,57,968,25,1092,1976,16963,1856,29],[0x2538c1ec7356a4a0c2080a419c02a05071]),
(0x3010f1847603802f00e3871c6e0dc3ffff000000000,[0x1603110c13cd00,0x308ab2406809c00,0x8967621f381800,0x290520c4c71cd00,0x1418859c0f34c20,0x1040434ceb1b0a0,0x215021cc31348e0,0x410c728c530c800,0x410e628c530c400,0x94da571a2c22c60,0x8040f309275a180],[579,12875,54,692,18,14,1804,46,38,6,2,300,316,1920,1536,20931,49,2348,2336,16967,1560,61,1948,9,712,2236,715,1984,25],[]),
(0x81e08143318c017808781cc1ccffbffff000000000,[0x80461c1122cc80,0x214461c0f10cc00,0x525b0649c27c560,0x53a534ad916c1e0,0x38dc28a26469580,0x5be2d53a534c180,0x188e8248b10b000,0x11e4598c2d43000,0x311e79941043820,0x122213cc8d2b060],[8779,8775,50,42,38,18,708,10,432,2,1920,200,1808,2312,2184,707,1696,1692,13,2192,2304,1944,1096,73,69,964,53,1072,1952,2240],[]),
(0x82b081383107018e05383e03e0ffbffff000000000,[0xc513048cc134e0,0x4c5e0749b052d80,0x6ca2f64d2158940,0x411a598c4f0b800,0x6a64e645e050560,0x87121a653a020,0x1c43094d344880,0x5a9934c1b17c9c0,0x4a9b063a4f8a160,0x2220298cce2bce0,0x807224ce6120a0],[8779,8775,50,42,38,14,572,1932,6,2,304,328,1804,1664,707,2176,1952,2332,9,2200,69,1940,1824,964,2204,2072,2076,2304,836,712,2232,1076,5295,2068],[]),
(0x82b08107313801f0053831c31cffbffff000000000,[0x104921c0b339800,0x5a9b0649cf4ce20,0x532035b5cf4ca20,0x1c5132b8ed33080,0x1a2662144d0b000,0x549cc5be334c1a0,0x5be3063a534b540,0x3924628c510b000,0x104123160898ce0,0x549c08bd2d5b200],[8779,8775,50,42,38,14,560,12867,6,2,328,1804,316,1920,2188,69,2304,1696,2352,1816,1084,73,2200,17,968,688,2204,2324,1984],[]),
(0x83c08198310700ce00f83e03e0ffbffff000000000,[0x314231411124ce0,0x18a00204f3348a0,0x8a5b0649c050560,0x106530222369180,0x8a714498400da0,0x5c9c96c18f8cd40,0x188f23308809400,0x391c098d0f2c0c0,0x50614cad230e0],[8779,8775,50,42,38,22,836,14,1932,584,1812,6,2,304,2304,2196,1664,707,57,1952,53,2316,1696,1820,9,1084,2060,2180,1984],[]),
(0x80f080b83138028e0c3831c31cffbffff000000000,[0x5a9934c1b17c9c0,0x104b12411331c00,0x7a5906ba4359140,0x2226628c4d0b000,0x945424a20d0b000,0x6b1e874caa1ac80,0x1e28848ca0a440,0x4ad936c22e93d40,0x2226028cec0b440],[8779,8775,50,42,38,18,14,688,12867,6,2,328,1804,700,2304,1932,73,2200,1676,69,2224,1948,53,2176,1696,2232,1992,2048,21,960,1096,836,5295],[]),
(0x827080d83158024e063829c29cffbffff000000000,[0x5a9906ba4f4ce20,0x1a2652184d0b000,0x388921c0d309400,0x4b6035b1d1549e0,0x5a9934c1af8ba40,0x116483c4d304020,0x115874046034480,0x545e07492d5b200,0x5c5f06ba4c54d20,0x20d0f999c768980,0x24da561dc61bd00,0x20cc144c0c134e0],[8779,8775,50,42,38,14,560,12867,6,2,328,1804,324,2304,1676,1948,2176,2352,53,1812,2224,1932,968,572,17,73,1984,704,69,1856,65],[]),
(0x836080f03170021e027823c23cffbffff000000000,[0x188b2240d309c00,0x532134b572745e0,0x4082700cd32c480,0x30d8708900248a0,0x5be2c939534c1a0,0x549c07c56d83120,0x3082800cf32c880,0x2cd8369d0f238c0,0x7b99069d6449540,0x6355271a244bd60],[8779,8775,50,42,38,18,688,12867,10,6,2,456,1808,452,2304,1936,2176,53,1696,2352,1820,1680,1732,2364,1688,2232,840,1092,960],[0x2728c1ee62daa4a0e62906208002c7060f]),
(0x101e01943618c021e03981cc2f05e3ffff000000000,[0x405a49186c12c00,0x188f3448ae03420,0x8064440532c8c0,0x4b6085398f94560,0x3c51313c65691c0,0x53e4d6457074d20,0x4c444c6b3b0a0,0x1a26491c4e0b400,0x21423345133c040,0x188e8248b10b400,0x5b1484cdaf74240,0x4832c8f314100,0x448f31b041681c0,0x4182404c4c3aca0],[8779,12871,54,46,1068,1568,38,18,10,436,2,200,1936,1800,707,2304,57,1944,2312,5,1852,1536,1964,1948,2368,452,2204],[])]

set_option maxRecDepth 9999 in
private def da_19_10 : Ds := [
(0x102b019386107014e07c03e031c63bffff000000000,[0x4b22852db07c9c0,0x10512244b339800,0x4002412cee2b460,0x104063949344860,0x6b9915be4854d20,0x411a61944c0ac00,0x1c10b215e661e60,0x415c468c4c0ac00,0x7366c8c9e250520,0xa530a22571da0],[8779,12871,54,46,1068,1568,38,14,6,2,308,328,1932,1792,707,2348,2304,1952,49,2332,73,1944,1548,9,1556,69,2324,572,2076,17,836,65,1984,57],[]),
(0xde01943618c03fe03981cc2f05e21f0f000000000,[0x18807444d22b480,0x290020c5101cce0,0x188e8248b10b400,0x448f313061681c0,0x38a668a08e1b4a0,0x340f322caa0a400,0x62e669220d0b800,0x5266689e0d238a0,0x5bdc06c10a92580,0x19e4544c0d13820,0x6b9e79222b1b040],[12875,12871,54,46,38,18,676,1296,10,2,172,436,707,1800,1536,25,1824,2116,2192,1308,704,1560,1072,200,2204,2304],[]),
(0xc2b0c1381907018e043829c3e07c3ffff000000000,[0x4ae08531d16c9e0,0x1904e0c10734ca0,0x8a330224759980,0x401a27048c32c60,0x411651984e0b400,0x314871a0530b800,0x190c82cc103b840,0x536534ba3063d60,0x5320b7c5d26cd20,0x39a43894530c000,0x7b964641099a9a0,0x21830138e82cc60,0x62e717b64e52120,0x6cdf17418448d40,0x8a6b8a24701980,0x219e16946e3c100],[12875,12871,46,38,14,6,2,300,8883,572,1932,564,1676,1536,33,1592,1836,2060,699,1076,1688,17,1940,2076,1568,9,2120,2116,824,2364,12859,836],[]),
(0x60c1e80f06170021e047823c7fcffbe1f0000000000,[0x188d12c11309c00,0x10d275221104c20,0x221232984e0b400,0x414e3310530c800,0x3150f24da391dc0,0x312722a1e3705a0,0x62e7073e324b540,0x188090cd4681e20,0x52573645e0705a0,0x93a687b48b330a0,0x219012bc6e3c840],[12871,54,8891,46,38,22,18,820,828,1936,10,6,2,420,1332,1280,1808,57,715,1828,41,1824,16963,2076,1860,1340,25,1092,73,1992,711],[0x2538c1ec5b5ca4a0e62906208002c409b0]),
(0x61c0e80b83138028e0ff831c31cfc3f1f8000000000,[0x310430c80544ce0,0x290330484719900,0x214cc3824240460,0x2158669c6f94d00,0x1a1262144d0b000,0x4a9a26426f8b960,0x60a14e2659d20,0x1a1e62c82d230e0,0x410c728c520b000],[587,12871,50,42,38,292,1416,18,14,688,700,2,6,1932,1408,2200,1676,53,1956,21,2224,1732,324,2072,1700,2076],[]),
(0x61c1e80f03170021e0ff823c23cf83e1f0000000000,[0x188d12c11309c00,0x221232984d0b000,0x5aa224cc0c0b460,0x8ad504b84d0b000,0x105474826b84460,0x414e3310530c800,0x52d337c590681c0,0x40d87100b1204c0],[12871,50,8887,42,38,22,18,816,828,1936,10,6,2,420,1456,13,1408,1468,1700,715,1680,45,53,1956,2076,25,960,2336,1992],[]),
(0xcf018b8613803fe063831c51ca3b0f87000000000,[0x5386f2b1644cda0,0x104922c4e604d00,0x11e23820d30c800,0x21e6628c4c0ac00,0x62d2451dcf1c0a0,0x6b8aa23d634a180,0x491c660e6d52ca0,0x62a455a66f741a0,0x30105104933c460,0x8263820f2144c0],[12875,12871,54,46,38,18,14,684,1548,676,6,2,692,8875,21,1804,1292,2084,2048,2176,707,49,2348,2304,324,2072,1864,57,960,1096,1988],[]),
(0xc0f0c0b81938028e083861c31c63bffff000000000,[0x4b20352dd27c5a0,0x9c8304a724060,0x88b2244f341800,0x3148819c530b800,0x731e55b66922860,0x291001ccec12c20,0x1c2513d1224060,0x20e5104d21cc80,0x53e2e641724cda0,0x5364f8b9704cd80,0x1062499d10048c0],[12875,12871,46,38,18,14,684,8883,700,1932,6,2,692,1676,21,1948,1688,2348,1548,699,2364,952,49,2220,820,57,1352,2116],[]),
(0xa0f030b8c138018e043851c41cffbffff000000000,[0x88902c8c83cc00,0x20440bcf12c860,0x31c251311024c60,0x291c7799b31a180,0x11e23820d30c800,0x291d319de6621a0,0x5b6307b25353920,0x53e134ba4c5b620,0x6b1f071d6448d40,0x380430b4d02c880,0x20f121a4309440,0x215931a1a671de0,0x2926638c4d0b000],[12875,12871,42,38,18,14,692,1676,6,2,700,707,1932,1096,2096,1560,824,1952,21,2332,57,1080,2236,1860,2100,832,944,2364,1720],[]),
(0x60c1e18f0617003fe047823c43c87be1f0000000000,[0x290cc42dc768240,0x915d369d68610c0,0x938ef2b5865a080,0x2a2673106d0b840,0x11c251811024cc0,0x311b229dc860160,0x3311392dc469ca0,0x81474a21314460],[16967,54,8891,46,940,1564,38,22,18,820,10,6,2,420,1332,1552,49,1572,1280,1808,57,1828,715,1324,25,2076,13,1092,960,711],[]),
(0x61c1e30f0c170011e047843c43cf83e1f0000000000,[0x3118f2a1a091dc0,0x218ef2b980921a0,0x8844a00e135a120,0x299a8611f371e40,0x4e305a92310401],[16967,58,8895,50,944,1692,42,38,22,18,824,10,6,2,420,25,1700,1464,1936,1680,1956,45,61,1408,13,53,715,1456,1092,2100,1728,2336],[])]

set_option maxRecDepth 9999 in
private def da_19_11 : Ds := [
(0xa10e6047c0b8028e08006e05e0ffbffff000000000,[0x221c728c5209800,0x104ad241c834c00,0x21428708d301c60,0x5be0e8b5534c980,0x39073148310401,0x2a1e18987224ce0,0x8c4094733a1c0,0x29e4e43cd124c60,0x1066e81da602180],[315,12875,824,2240,42,38,1464,16571,2328,18,14,6,2,1604,2188,2048,49,2316,2072,2356],[]),
(0xa01e6143c18c00e601802f07c0ffbffff000000000,[0x398a3238520a000,0x30dc43951310400,0x195d33104809c00,0x5b62e83d3264d40,0x418270486d2cc80,0x10c8e2bcd13cd00,0x80ae2347044cc0,0x3a2261c85323ca0,0x3044540cf303880,0x5a588549d06c5e0,0x720e61b4530bc00,0x63c0a745a358920,0x63669741e050560,0x513330ae13460],[443,12875,42,38,16699,952,824,18,10,2,2332,2072,5,715,2184,2048,1688,2192,180,444,69,65,2064,1948,964],[]),
(0xa0c66113c12c01a604003b0670ffbffff000000000,[0x39028048d014c60,0x19893008282b8e0,0x1a22e3bcd32c840,0x39073148310401,0x5be0e931514cda0,0x30c532a1c121c00,0x4a968649d06c5e0,0x5a9d07c5a360920,0x19dc110106990a0],[315,12875,824,1560,568,440,10,12867,42,38,1464,2,176,16571,2320,2184,2048,8887,2064,5,964,1680,192,1932,2336,2248,2316,49],[]),
(0xa14661e0c18c00e6008007c570ffbffff000000000,[0x21a280c8131c040,0x320e2184132b880,0x5be0e93133545a0,0x39073148310401,0xd13710a709840,0x21a251c0530c800,0x18a658a0920bc00,0x730cf0354559d20,0x5a9d07c5a360920],[315,12875,184,2,824,12871,440,10,42,38,1464,16571,2072,8895,2328,2176,704,452,1688,13,1932,2048,576,1736,2100,29],[]),
(0xa066603cc0f0021e080070c730ffbffff000000000,[0x41e060c8131c440,0x31d0e28c020cc80,0x2902800cd3138e0,0x39073148310401,0x5b24e8b5f354120,0x5a4d03b62f93940,0x41e061c4530c800],[315,12875,184,2,952,26,12867,440,10,42,38,1464,16571,18,2200,8887,2056,1988,2328,1600,21,1736,2180,1096],[]),
(0xa1586078c1e0003e001861c54cffbffff000000000,[0xa2072447314800,0x2a08070473308e0,0x3882e030932c460,0x2182e035122cc60,0x5b24e83d33545a0,0x20c2e135132c0c0,0x4188519c530b800,0x41a243c8530bc00,0x28de2331133b5c0,0x4a966649d17c1a0,0x11cc80b80524c60,0x4a96e8b4f2641e0,0x8a47244d344000],[443,12875,312,1544,42,38,1096,568,2,16699,711,1080,200,2336,2064,448,1680,964,2208,13,1464,2320,1952,820,2048,2204,1688,688,1556,576,2056,1944,1604],[]),
(0xa1706078c19800ce003861c51cffbffff000000000,[0x104921c11331400,0xa21301e4589840,0x11a249143004d00,0x320330384521c60,0x5be0e8b5534c980,0x410e11941333840,0x2071248e60b840,0x6b1f07156448d40,0x31d13189c028480,0x730cb1bd2451da0,0x21da11a0af34dc0],[571,12875,42,38,14,560,1548,6,2,572,824,12871,16827,1688,564,1080,17,1952,2068,707,2204,1676,1992,688,2336,964,2176,1948,2208,2052,2072,832,1684,1092,1480],[]),
(0xa3306078c1e0003e003861c19cffbffff000000000,[0x314e24488e0bc00,0x3202713813190a0,0x11607098931c800,0x3a04e0b0d324460,0x3224329c530bc00,0x21a07194530b400,0x3922540c530b000,0x5b62e931337c140,0x4148231c6e0cc00,0x71da82b0c91bc80],[571,12875,16827,42,38,30,22,14,6,2,1092,576,2324,1948,1684,25,2304,840,715,2204,1676,61,2236,2224,1564,2060,2356,17],[]),
(0x208e60d8c158014e013849c6e0ffbffff000000000,[0x104712410704ca0,0x410d31c84f2b8e0,0x4c9835a9b1741e0,0x52db34c5d07c980,0x19c520b8a021900,0x3910530c530b800,0x4a9d16c1f261d60,0x532534b62e83d60,0x10503280d3244e0,0x1c8d3434ae3bc80,0x9664100f034500,0x4102f138a71ccc0],[8779,12871,42,38,14,584,6,2,1536,1676,1092,572,2100,1952,1080,2076,2316,699,73,304,2332,17,1560,1988,2368,1592,828,2336,9],[]),
(0x20f060b8c138018e023851c61cffbffff000000000,[0x88b2244f341800,0x7a5b17324458d40,0x21e6628c4e0b400,0x380450b4d024860,0x635d07cd2551160,0x28ce64105303820,0x11e23820d30c800,0x4c9805a20f53a20,0x408b21c4e60cc00,0x190e22cc0d0b900,0x73da864c6b228a0,0x525907ca6e8b560],[8779,12871,42,38,18,14,688,1548,6,2,692,700,1676,2304,707,73,1932,1560,2360,328,1692,2356,21,952,69,1728,1080,57,2372,2368,1592],[]),
(0xa0f060b8c138018e003851c61cffbffff000000000,[0x1950c381c2204c0,0x290f330c4e0a000,0x88922c10604ce0,0x11e23820d30c800,0x2b84d430e61cc80,0x5be0e8b5534c980,0x202730873244a0,0x11e259183004d00,0x29c330384819880,0x104902c8c83cc00,0x194ec41261309c0,0x73ccd4316349540,0x81425a20e89e40,0x39073148310401],[571,12875,824,42,38,18,14,6,2,688,1560,700,692,1932,1676,21,16827,711,2072,1080,73,952,1600,2100,2200,1988,2076,69,61,65,2180,328,2056,1552,49],[])]

set_option maxRecDepth 9999 in
private def da_19_12 : Ds := [
(0x1104e9087a047820007f86e05e0ec3ffff000000000,[0x310e27a023048a0,0x28c4f090f332000,0x1c853044f44c60,0x1a1f139a01200a0,0x41a0590a2724c60,0x1a1f229e2030880,0x4164189c931c0c0,0x41640818911cce0,0x220a11ccf004440,0x102670bd0c23460,0x3d073148310401,0x19a0289c922a500,0x19e219148934100,0x1964281911224e0,0x41262914d13c060],[319,12875,572,14,1824,38,580,6,2,308,2316,2060,2196,1536,715,9,2356,1340,1080,45],[0x2728c1ee6b16a4a0e628c4408002e08263,0x272845ee6356a4a0c728c4408002e082a3,0x271849ee5b58a4a0c538c4408002e082c3]),
(0xa36060f0c170011e007843c13cffbffff000000000,[0x188b2240d309c00,0x10cb0448e60cc00,0x2a1a374ccc23ce0,0x5b62e931537c120,0x414c72304f0b800,0x188080cc903c4c0,0x63dd16a16549140,0x39503310530b800,0x4082700cd32c480,0x5b24d8ba0f54d20,0x5a66e931f06c540,0x525865c9d17c1a0,0x635f074d2559140,0x100d009e449a060,0x23a6179d0c334a0,0x2a1a179cce23000,0x29de16190e23400,0x2a1a1618ef23800],[12875,12871,42,38,18,10,6,2,692,1680,688,1552,700,707,1936,2076,1952,948,1992,2328,828,1600,57,21,1072,2100,1988,2048,61,12867,1736,1480,2176,1464],[]),
(0x110c69093a053820007f86b05b0ce3ffff000000000,[0x19cd20a1e011480,0x29c93309001bc20,0x7986d12c9109400,0x190cf404a014ce0,0x1bd061149009c00,0x41640818f114c60,0x41e26810732c840,0x28444019e39a0e0,0x79167330ad0a400,0x206479804c1b500,0x40ca614c910c000,0x298020c4f342c60,0x40ce114cd004880,0x40ca114c11340e0,0x9167330b37b400,0x196463c49014d00,0x10caf424113c0c0,0x1964114cf024500,0x799220048b2b4e0,0x19887cc8b3b420],[319,12875,444,10,1824,38,452,2,180,2312,2196,715,5,1956,2228,2096,2092,1340,2332,2356,13,1080],[0x2538c1ee6b12a5a0e62906208002e08233,0x2728c1ee6b16a4a0e629062080030082a3,0x2119c9ee5a58a6a0c43946208002e082c3]),
(0x110f09087a047820007f86e05e0c3bffff000000000,[0x795a430c510ac00,0x29de82086104cc0,0x2902b145f31a0c0,0x3d073148310401,0x2a16189c9334060,0x221e628c5009c00,0x3a024140131c8a0,0x29a0f42cf31c480,0x21a0f89d651a120,0x1da861a4f0a440],[319,12875,2248,1080,38,1340,18,14,704,6,2,2188,2304,2076,1732,715,21,2332,9],[0x2728c1ee6b16a4a0e629062080032082b8]),
(0x111b090b8a078820007f861c51c93bffff000000000,[0x7924628c4d0b000,0x11f33204339420,0x1844433d0504ce0,0x7922530c4d0ac00,0x7920538c4c0ac00,0x40827018b324460,0x2156069c737b0c0,0x79da26186b224a0,0x120030ccf134880,0x4082601cb324060,0x21de81cccc12c20,0x21560619ed1cce0,0x408050cc70348e0,0x2198269df31aca0,0x1966623d0c134e0,0x40827014d324860,0x7956269c6c224c0],[319,12875,316,6,2,1824,38,324,320,14,2304,715,2176,49,17,2356,45,2048,53,9],[0x233849ee5b52a620c52040311c02e08239,0x2309c9ee5a5aa620c42840311c02e08259,0x23094dee4adaa620862840311c02e08299]),
(0x140f060b8c138010e023841c7fcffbffff000000000,[0x120b1248c309c00,0x290603bc2e33500,0x104b0244f332000,0x2144f0b50734c60,0x12003384b334880,0x299c7789a824c60,0x4144f0b8c720060,0x29de0718931b500,0x41643390530b800,0x389a0304b31c080,0x2902e13513198e0,0x418430bc132c480,0x2926638c4e0b400,0x214c11cd0d03c40,0x1a44820293c440,0x88d3048b0444e0,0x320821c4b303c20,0x408030ccd22c480,0x2926640c4f0b800,0x308040ccf12c060,0x221a179cae1a4c0],[12875,12871,46,42,38,18,14,6,2,1988,952,703,2208,948,1728,2332,1080,65,2076,29,73,1864,57,700,9,2200,53,1096,715,21],[]),
(0x110789033a00f820007f87c0730e1bffff000000000,[0x398af248500a000,0x9cc21948804de0,0x2bd0321c5009800,0x114e61bd040cc00,0x41ca6248530c000,0x11da41a1f30c400,0x10ca1234eb04de0,0x791a51306b0a400,0x2902704073430c0,0x10c060c48d3cd00,0x1d83098927cca0,0x5287c88c334e0,0x10d287c40b334e0],[319,12875,956,26,1824,38,964,18,704,10,2,2328,2072,715,2064,1552,1080,5,2184,13,1092,21],[]),
(0x1101e906ca053820007f86b064cf83ffff000000000,[0x2bd0321c5209800,0x390cf2c4520a000,0x1844f4149301cc0,0x20c0f418a114ce0,0x1bd0611c9009400,0x4ef43453244c0,0x29a041c853430e0,0x100a1219e39a0e0,0x21a2f434f204c20,0x79965030291b440,0x18826030f32ade0,0x188ef4303034ca0,0x79964134690b000,0x29a0f430f314860,0x3920f424722c440,0x3962f4243224000,0x115641a4307b000],[319,12875,956,38,1824,10,448,432,2,2332,2204,2056,13,715,1956,2068,1080,2176,1340,5,17],[]),
(0x11146906ca053820007f86b064cae3ffff000000000,[0x209e71a0262c800,0x1844f4149301cc0,0x3907113d0609400,0x200537a02519cc0,0x7946712c900b000,0x3d073148310401,0x1964f4309014cc0,0x3820f4047114ca0,0x20446180b33bd00,0x19a0f430f32c840,0x412063c8b11cc40,0x41022048f31c4c0,0x795a732c8c0a400,0x1da87c4cb22420,0x11687c4ad0a4e0],[319,12875,1080,38,1340,10,448,432,2,2312,2204,2176,5,1956,2068,715],[0x2728c1ee6b16a4a0e6290620800340829c]),
(0x110aa9033a00f820007f87c0730d53ffff000000000,[0x1bd0609c9211400,0x2bd0321c5009800,0x41a422c4331c0e0,0x1bd0511c9109800,0x8c0623d0714ca0,0x10de4320050cce0,0x321f319c4509000,0x41a441c0332c4e0,0x416241c05234ce0,0x31225140733ad00,0x11a60ac6c7cc40,0x18a460c4ad3cd00,0x950f3b05324800,0x983234b37ac20,0x9860acad24de0,0x78565130c903480,0x3090f3ac7304480,0x791a51306b0a400,0x3a0651403124cc0,0x39a441c031424a0,0x791a60244c1ac20,0x309e80448b1a4e0,0x41c832c41334040,0x3a0c3248132c020],[319,12875,956,38,1824,2332,836,20671,2072,715,2068,2200,17,2324,1080,1340,1,2316,2080,2188,2208],[0x2728c1ee6b16a4a0e62906208003608269]),
(0x111e0906ca053820007f86b064c87bffff000000000,[0x886743c80348a0,0x10c2f430f234ca0,0x467144b244c80,0x1bd061149009c00,0x20446180b33bd00,0x29c6f42c1334080,0x205603b4b37c4c0,0x3146f12c133b080,0x810f1b45334880,0x1890f3b0102ccc0,0x41e450c0131c440,0x3d073148310401,0x826f434b134880,0x29d887c0cb12460,0x21da87c4cb0a400,0x2988f3b00b14c60,0x924504c5143460,0x18a6f430922c0c0,0x78da53088c0a400,0x1a230bd0d224e0,0x795a23248c02c20],[319,12875,1080,38,1340,10,448,432,2,2312,2176,456,1544,2056,1596,715,2304,25,1476,2192,17,2068,2204],[])]

set_option maxRecDepth 9999 in
private def da_19_13 : Ds := [
(0x111869033a00f820007f87c07309e3ffff000000000,[0x1bd07110d209400,0x881321c6f418a0,0x1bd051189109c00,0x285e29a0c021c60,0x2bd032185009c00,0x41e461c0512cc80,0x3d073148310401,0x416241c05234ce0,0x416243c8d01cc40,0x91a7015f313060,0x398250406b44c80,0x188270449333500],[319,12875,1080,38,1340,26,964,960,18,10,2,2312,2200,2064,5,715],[]),
(0x1010f184760b802f00a3851c6e0dc3ffff000000000,[0x20e6d29e41889c0,0x41603310530c800,0x2a032144d319c80,0x215c869a331c8e0,0x1058859e1333c00,0x20ca23ad0e0b4c0,0x2164289e6d43860,0x52670749f163560,0x804f34e055a180],[8779,16967,54,46,38,18,14,712,6,2,1920,300,692,1804,707,1588,2316,1536,1948,73,49,57,2348,1560,1836,840,2208,2236,21,9],[]),
(0xc10fc04718b8037009c05e051ca3bffff000000000,[0x29032144d319d00,0x4b64753a2f64160,0x380440accd2b860,0x2918859a2794c60,0x20ca93ca265a180,0x83a666bc0a0a440,0x391a61944c0ac00,0x2c8f3191668a180,0x104b02226331c00],[12875,12859,952,46,38,18,14,684,2120,6,2,1548,316,1920,711,9,1944,49,1964,1564,2228,1664,715,1728,53,1732],[]),
(0x810f0e4730b803fe0bc051c51cdc371b8000000000,[0x9a681008a2ac60,0x2a1a688a4724c60,0x525d2019e158a00,0x56871a6912a00,0x5ba427814c83520,0x525a26426f5c9c0,0x20ca0320520cce0,0x2a032044c724c60,0x482415894331600],[8779,16963,50,42,38,1480,944,18,14,6,2,292,1676,712,1792,2340,1456,2316,45,1408,73,711,1700,53,21,1820,312,2368,2208,9,29,25],[]),
(0x282e10ef0300f03fe04787c07c087a1f0f000000000,[0x299605212e240e0,0x2992859dca84c80,0x238ef341454a160,0x188d22c4f30a000,0x21d832984a0a400,0x8da861e3314800,0x5a8cd23e7071d20,0x311335a15071ca0],[12875,50,8887,42,38,22,18,804,824,1808,10,6,2,432,1456,25,1424,45,711,1700,1436,2208,1480,1720,1840,968],[]),
(0x61c1e80f07170021e047823c23cf83e1f0000000000,[0x2a1e0930ee33480,0x86a8057389d20,0x290cc43dc768240,0x10168546690c060,0x315b371d9223d00,0x54e235a42e13600],[12871,54,50,8891,42,38,22,18,816,828,1936,10,6,2,420,25,13,1808,57,1828,1408,1456,2208,45,715,960,2076,1984,25163],[]),
(0x500f019078738010e0ff87fc3e07c18ec7000000000,[0x19567410090a840,0x2142f1451331c60,0xc1130098691d60,0x649704344a0a400,0x1056761a5304100,0x2910f1c66651d20,0x40405124eb1c880,0x2914649df144c60],[12875,12863,968,54,46,1596,38,18,14,676,6,2,300,711,1536,2204,1944,1292,49,1964,33,1312,1084,1600,9,1348],[]),
(0xa0f0c0b8b138008e083831c21cffbffff000000000,[0x120b1248c309c00,0x290ec021c230460,0x2144c0bcd319d00,0x88b2244f341800,0x1b909291e669d80,0x20cc13950e04c40,0x21473439e661da0,0x11a488163301c20,0x635f174d2451560,0x7b0e87348a1a4a0,0x20ccf09d80408a0,0x1062499d10048c0,0x9131c0a63c420,0x41da0788922cc60],[12875,12871,42,38,18,14,6,2,692,1732,956,715,2224,2200,1820,1676,69,33,1992,1092,2104,21,2228,49,1084,2356,1076,61,53,1856,1844],[]),
(0x1104e9107a08780300f385e03e0ec3ffff000000000,[0x391e530c520a000,0x2848743c6234c00,0x3082800de43cca0,0x39824101132bc60,0x19031148a83ccc0,0x10de0390a144cc0,0x190ce2ca6889e00,0x19a703964288480,0x248ae34e2819e00,0x3d073148310401,0x3222081c922a460,0x1a22780a4534c80,0x240ee2ca6889860,0x780480a4cc3aca0,0x1c0ee3126891620,0x1c50e3126581e40],[447,12875,38,14,568,20799,1804,6,2,308,304,1664,2328,1536,65,828,9,2080,2068,49,2200,715,53,45,1732,1340,2368,1600],[]),
(0x111469113a09380180f985b03b0ae3ffff000000000,[0x202474044f1b0c0,0x186823c53384a0,0x188100c5072ccc0,0x1a2248065331440,0x91737a1a501d80,0x90e3320b303c40,0x10ca63c81324500,0x10d0e3466791600,0x10cce2ca6889200,0x79d866948b0a400,0x91683b0b3035e0,0x11a722a22119200,0x94c4a1b224821c0,0x791656a0ec0a400,0x19a6544430148e0],[447,12875,38,10,440,20799,1800,2,180,176,1664,2328,53,1552,1536,2204,828,2356,2336,49,715,2072,45,1568,1680,5,2372,2200,1600,1408,17,2196,1340],[0x2728c1ee6b16a4a0e62906208003808323]),
(0x113069143a0c380600e784f02f03e3ffff000000000,[0x118a123c033c900,0x40024794d338c40,0x8d13008a733c80,0x11c2030cb343c80,0x3988d2be6808800,0x39068114d30c400,0x2146e14e0692220,0x2906e14e2090600,0x214323c0c81cc40,0x785236a00c32ce0,0x2144e1ce2691e00,0x93a6d8458549140,0x2144e1ce0788640,0x9c8313386d2b080,0x2904e1ce2891e00],[447,12875,38,18,696,20799,1808,10,2,452,180,1536,2312,49,444,2184,2056,1688,2092,715,1476,5,1664,1692,53,45,1340],[])]

set_option maxRecDepth 9999 in
private def da_19_14 : Ds := [
(0x110789033a00f818009f87c0730e1bffff000000000,[0x80872c86f430c0,0x901311de829860,0x39823044b244c40,0x184a7020cf24c40,0x398a8248530c000,0x188ef334b304420,0x404a4019e714c60,0x290471c01332d00,0x791a502c2913060,0x214661402f42ce0],[447,12875,38,26,952,20799,1816,18,10,2,452,704,1552,2304,49,1340,1664,1672,2064,53,1084,715,2336,21,5,1096,1088],[]),
(0x112a890cca03c80060fe070c4cc55bffff000000000,[0x38cc11488c03ca0,0x311e038513188a0,0x20e262882d03d00,0xa242010713cca0,0x305e040c453cc80,0x3980f0b09014c60,0x74a6c8c1a148140,0x40c80388332bcc0,0x2142f034f31c440,0x3d073148310401,0x79185334eb12460,0x4182f02c7324040,0x19c0f0b09214cc0,0x10d6533513231e0,0x29c030bc8814cc0,0x94c2a03603895c0,0x321843ac707a440,0x11185334eb1cde0,0x789261acec43480,0x789241acad33100],[447,12875,38,2,184,20799,1792,1092,960,2332,45,49,2192,456,2208,1340,1560,1680,2072,65,2076,1672,1564,308,715,708,1684,832],[0x2728c1ee6b16a4a0e62906208003a083a4]),
(0x1129890c3a00f80600e787c04f059bffff000000000,[0x806c448c4794e0,0x91e8194f301840,0x290d34487009c00,0x120662bc8104ce0,0x10c8f2ac13444c0,0x38cb323c4809800,0x28602200d33c900,0x3d073148310401,0x95e40205331c60,0x214c33c43014d00,0x40c8f2ac3114cc0,0x9c8f2b053048c0,0x121a71a4317ac00,0x84c8a2ae4672220],[447,12875,38,18,696,20799,1808,10,2,452,180,2304,1672,1340,1536,69,2184,715,13,1092,968,5],[]),
(0x111b090b8a078800e0fc061c51c93bffff000000000,[0x405e0188a434ce0,0x30c2b13c08214e0,0x28444400d31c8e0,0x2198869cb37ac60,0x23c4c42cb3198e0,0x102700a1c488e40,0x121c589e500cc00,0x20ce22a0cf04c20,0x8ba6d8496150920,0x21da8594cc1cde0,0x408c4080733c4a0,0x31c430bc0544c80,0x3920598c4c0ac00,0x50e14e0689640,0x790d31b10d3aca0,0x79128618eb2b460,0x8329a1c789a00,0x670121c489640,0x8271121c791600],[575,12875,38,14,556,1420,6,2,312,1792,564,560,1676,2080,1548,2208,1096,2324,45,1436,1952,1432,2336,328,1476,1340,960,1732,836,1084,2352,715],[]),
(0x1120e9087a04780700e386e05e07c3ffff000000000,[0x806f2090534ce0,0x104931bca741800,0x2a24089c9334060,0x88ed44c04315e0,0x8931bca839820,0x194ce2426792220,0x3d073148310401,0x1cc4120af1cc20,0x20cb389dc891a00,0x192532a1c689e00,0x191062cc103c440,0x4186f208050cce0,0x5237890c3acc0],[575,12875,38,18,14,696,1804,6,2,300,1408,308,304,1664,1536,2208,12867,2080,2220,69,1340,20927,65,968,2228,45,57,1724,9,1092,715,61,1864,1592,1464,49],[]),
(0x112b090b8a078800e0fc061c51c53bffff000000000,[0x405e0188a434ce0,0x1063301dc682240,0x1957379da622180,0x12245818110cce0,0x320811c4eb14c00,0x39603910530b000,0x83a6b9458250520,0x8870244e604d00,0x799886aca922860,0x80463a0931c0a0,0x2924698c4d0b000,0x31d02190332bc00,0x7956869c6c224c0,0xc0ce149078cc00,0x653121c789600],[575,12875,38,14,556,1420,6,2,312,1792,564,560,1676,2080,1548,1736,1068,2332,2200,20927,1684,820,1564,1340,2208,1556,688,1600,1432,57,2228,1864,2312,1592,715,1596],[0x2728c1ee6b16a4a0e62906208003c08398]),
(0x113c09198a078800e0fc061c19c0fbffff000000000,[0x88d32c080444e0,0x11647098931c400,0x41ca23100f0cc60,0x314e24447302c20,0x320b3389e118080,0x795861ac8d3a500,0x20c4f0b4f3348a0,0x93a6d8458048540,0x29e233200b13c20],[575,12875,38,30,1068,1436,22,14,6,2,312,1792,836,564,1684,1548,2076,2196,1564,1340,1736,1428,2220,45,1596,2312,1472],[]),
(0x1120ea087864780700e385e07fc7c371b8000000000,[0x11e3114c13cd00,0x3d27534cb0b040,0x3248f1a8520c400,0x48f288f340cc0,0xa8eb12413799a0,0x88d3395e440c00,0x20e7241a01888a0,0x5240c0bdc6589a0,0x1040534cea1a480,0x390c828c530c800,0x8ca703388a1a4a0],[575,12875,38,18,14,696,1804,6,2,292,300,1408,308,1664,1280,9,8875,41,712,53,2340,1468,20927,45,715,1596],[]),
(0x11a8103c214c836002782cc70c95bffff000000000,[0x80643404f2cce0,0x4e343cb114cc0,0x292471c11303020,0x18a4643cb303420,0x52e4c8c1ae7cd20,0x39a08244b30ac00,0x21d862ac6e14260,0x4533488f40ca0,0x321e7144730b400,0x4b9e86454b6c240,0x404c504c6724440,0xa1e71c45234c00],[8779,8775,38,2,200,1436,964,1556,704,188,2048,1696,1920,1808,2316,707,2200,1672,1812,1548,1092,2176,69,2108,1552,820,5,1932,1432,556,1676,2304,1944,1820,444,1968,1424,2336,1544,308,2076,1688,5291],[]),
(0x11a8100f214c830603e02cc7c095bffff000000000,[0x3c0d3238b10ac00,0x19a472901343c20,0x52e534b60f74580,0x21df32ac7134040,0x545855c9ed83920,0x40c40348f32b420,0x541a07b9914ae40,0x194060bcf324840,0x791b03156288e60,0x539e76c1328b160],[8779,8775,38,2,200,1536,176,192,1436,952,964,1792,703,2364,1944,61,1696,2068,1936,2316,2048,1672,2196,1096,5,1932,69,2324,1688,2192,576,8771,2076,1676,1416,2304,2200,712,1340,1940,1424,1548,960],[])]

set_option maxRecDepth 9999 in
private def da_19_15 : Ds := [
(0x123810332170830603e023c73071bffff000000000,[0x1882603d102cc80,0x536125c59373d20,0x541a07b9914ae40,0xc0ae01d8290e60,0x18833044a7440c0,0x406253804e1ccc0,0x31507248530b400,0x281e72046c34c40,0x38d133409108800,0x4aa4273cec8b600,0x2998724a6f03420],[8779,8775,38,10,452,2,1536,200,1416,448,184,1928,1792,1696,2076,61,2200,2324,2048,703,53,1680,73,2108,2332,2184,1068,69,2304,5,2356,1820,1684,688,1556,1688,968,1552,572,836,5291,41,25],[]),
(0x10b810632113825806983b0670d1bffff000000000,[0x487348732bd00,0x1890724033344a0,0x410070c4b31b440,0x532334c1af92dc0,0x10d13240272c4c0,0x19a25241133ac40,0x4c58492d4e7c1a0,0x95043ccc014860,0x5496f745936c120,0x924304ced43ca0,0x4ae466c18e7c540,0x398830c00f2cc40,0x6be716496150120,0x4d073148310401,0x4c96773e2c83540],[8779,8775,38,10,452,2,1536,200,1416,448,188,1800,1920,1696,2076,2192,2324,61,703,1944,2108,1664,1936,1560,5,2056,1680,2120,2304,2208,1092,1556,960,2072,712,2248,828,1348,41],[0x1f39422c6ad2a719072906208003478280]),
(0x10e8106c211c824606e038c64cc5bffff000000000,[0x221338e2591820,0x4b234473440e0,0x8c88e3c10f0cc00,0x10d686126f334a0,0x5496c8c1b37b920,0x31467140930b000,0x532238352e92de0,0x545925bdd34b600,0x4c5805c94f835c0,0x22133b8d10c8a0,0x4b9e86454b6c240,0x119a87966c1ac80],[8779,8775,38,2,200,1476,432,192,1560,828,1792,703,2316,2176,1428,1948,1696,2072,61,1936,2108,2048,1544,1676,2304,1432,300,5,1556,1080,960,1672,2336,684,41,1348,8767],[]),
(0x110e106c211c824606e038c64cbc3ffff000000000,[0x414040c8ee34c60,0x11c030bd1332c80,0x53dd1636125cd20,0x539e06c1724b220,0x44473238f20b400,0x18a472bd0c34c80,0x314033849314100,0x18a4743cb3234c0,0x316671c0920b000,0x52e4d8458f74d20,0x4b6087b94c92e20,0x1918814a6d2bcc0,0x20e651480f33500],[8779,8775,38,2,196,1408,172,192,1560,828,840,1792,703,2208,2076,1680,2324,1932,61,956,1928,73,1416,2048,65,2336,1812,2176,5,1436,580,69,1824,1720,1076,1936,1988,2204,1328,1984,2072,1992,1676,41],[]),
(0x114a10632113825806983b0670ad3ffff000000000,[0xbd13230f233400,0x549734c59073da0,0x122042c4d31b8e0,0x448531b4d123820,0x39a252410f1cc40,0x298030c113130e0,0x4c1a673d5162e40,0x539f25c1b34c580,0x220070c4ad1cc40,0x4b2215c9507b9a0,0x19a21148f324100,0x9188334b29bc00,0x1949004c48304e0],[8779,8775,38,8771,1096,964,1436,960,1696,828,1560,1948,1824,2320,2188,2068,1668,2056,564,1408,65,703,61,2208,2328,73,1536,1812,69,1924,688,2184,312,1920,1540,1944,456,1680,1416,2076,1428,180,2192,1988,956,2368,44,5291,832],[]),
(0x1168106c211c824606e038c64ca5bffff000000000,[0x80e3248b334500,0x5458f749736c120,0x390a8144d30ac00,0x31467140930b000,0x412471c4d30b400,0x4ae4473d506b220,0x111879bcad32c60,0x39208344b30bc00,0x4c58792d4e7b600,0x8cb2100c499d00],[8779,8775,38,2,200,1436,964,1560,832,184,2048,1696,1792,1936,2316,703,61,1428,1948,2176,2108,1544,1092,2192,1556,69,1416,2304,2204,5,308,1548,1680,556,2076,432,1676,1424,704,5291,580],[]),
(0x70c20100f2143831803982f07c0ffbdfef000000000,[0x31ca3248510a000,0x2846201d0494cc0,0x315123bc5109000,0xa044198132c8e0,0x4c5845ce0e7b540,0x290280446f3ccc0,0x11c922b81044c60,0x1488e2b0e018600,0x49073148310401],[331,12871,552,1480,548,10,448,440,2,38,1296,13,1920,2056,712,1940,2076,2068,2196],[]),
(0x70c60100f2143831803982f07c0ffb9fcf000000000,[0x398a3248510a000,0x9248194f301840,0x1ca60c88814c60,0xc460c8933b100,0x3004d3bd0509240,0x290280446f3ccc0,0x7b0ab2360148140,0x10cb2238333c100,0x49073148310401,0x8448b2b9f349d40,0x1218619c3303a40,0x21503340133c440,0x53dc55cd2d8b200],[459,12871,38,676,18,10,448,440,1296,2,176,2200,1920,5,1664,61,711,1536,960],[]),
(0x12e010632113825806983b067047bffff000000000,[0x18893448c704420,0x392480c4131bc40,0x536134ae4c73e20,0x410c72c4331ac40,0x39a441bc530c000,0x18827044b224d00,0x4531bca734880,0x5322073d2b941a0,0x298030c08c14ce0,0x299c79c10b13060,0x541a25c92c73e20],[8779,8775,38,10,456,2,176,1536,188,448,1440,1800,703,1664,2056,1948,2192,65,2072,2304,1428,1964,1560,1092,61,1936,1424,2312,2108,1432,2236,832,1696,956,2076,1988,1680,1324,2232],[]),
(0x71c20100f2143831803982f07c0f7bdfef000000000,[0x31ca3248510a000,0x49073148310401,0x8913380a691060,0x1488e2b0e018600,0x8c5331ca024900,0x10cb33a02624800,0x4adf35388d83220,0x290080c46f34ce0],[331,12871,556,38,1296,548,960,828,10,2,13,42,5,711,2068,2056,572,1920,1940],[])]

set_option maxRecDepth 9999 in
private def da_19_16 : Ds := [
(0x71c60100f2143831803982f07c0e7b9fcf000000000,[0x398a3248510a000,0x5a88c2b6117cd20,0x384a81c88234c00,0x32007184b324840,0x19c922b81014d00,0x49073148310401,0x80922b47333d00,0x80b241c441ccc0,0x5aa0d9c58479520],[459,12871,42,38,676,18,1424,10,448,440,2,176,21,2056,2076,65,1920,180,1664,2204,2208],[]),
(0x1348106c211c824606e038c64c2dbffff000000000,[0x305e03c85324060,0x9626440933b800,0x536125b2334bdc0,0x20d00148ad0ccc0,0x4934405129cc0,0x539e06c24b4b220,0x1982403d133c840,0x381020907134ca0,0x20caf41a6038440,0x53dc68b20b4b640,0x995a64308e1ac40,0x10b11cce209900],[8779,8775,38,2,200,1440,1092,1560,832,184,2048,1680,1792,1948,2316,703,61,1428,1696,2108,2176,1928,2328,1812,73,1544,300,2204,192,69,2072,5,65,1676,2076,2304,1672,432,1944,1548,696,2208,1436,1348,2192,41,840,1476],[]),
(0x70d0010632113825806983b0670ffaff7f000000000,[0x11e41220d128c00,0x30c93408b2080e0,0x180d32924241c20,0x91466130900b800,0x4c58773e6d52e00,0x49073148310401,0x1a2123b8d12cc40,0x31c050c10f1cc40],[331,12871,936,1480,932,10,448,440,2,38,1308,2184,5,1920,1944,2068,2208,956],[]),
(0x71d0010632113825806983b0670bfaff7f000000000,[0x11e41220d128c00,0x49073148310401,0x8d13308a491c00,0x3124519c530a000,0x91466130900b800,0x5a5f3538ed8b200,0x1c83304af44c40],[331,12871,940,38,1308,932,832,572,10,2,5,42,21,711,33,956,1920,1944,1936],[]),
(0x112a10a321e08318039807c570b53ffff000000000,[0x21a0513c730c400,0x5322d839f35c920,0x29e440807333100,0x4162131c7313480,0x1a20511c930b800,0x5639960f23040,0x21a051bc530c400,0x4c5865c9506b9e0,0x5322d82e4f74d20,0x4ae446c1ee8b140,0x2bd013308d9c800,0x20a630442b34100,0x11820acaf3c260],[8779,8775,38,8771,1096,836,576,1696,1424,572,1944,1564,2192,1804,2056,2324,1540,452,1824,1536,703,69,1692,2200,952,2184,1936,61,2236,1684,1416,1556,712,324,448,1688,320,200,48,1800,5291,41],[]),
(0x118610a321e08318039807c5709e3ffff000000000,[0x10c060c4f344080,0x191c69063014d00,0x80a33c10c24c40,0x539f34c5906c960,0x1a2132162110240,0x31028044af1cc40,0x385a4980ab430c0,0x4bdc06c1525c580,0x1948114cf232000,0x11060320f30c4a0,0x4c5825ca0d73d40],[8779,8775,38,10,456,2,1408,176,192,188,1536,2056,1696,1800,1944,2324,2192,1564,703,61,1920,1692,2356,73,2312,940,1476,1688,65,2184,700,1732,1684,1936,2336,828,2064,2208,1352,41],[]),
(0x70e001033203c81e0087870c730ff9feff000000000,[0x1c9051189109c00,0x194e60049392040,0x31ca3110120cd00,0x398a8240520b800,0x541a85cdec8b920,0x49073148310401,0x83e6b4322050520,0x398701390599220],[331,12871,1064,1480,1060,26,960,952,18,10,2,1312,38,2200,2048,5,1920,2184,1724],[]),
(0x71e001033203c81e0087870c7307f9feff000000000,[0x1c9051189109c00,0x19c13116460a080,0x49073148310401,0x1880728493920c0,0x398a8240520b800,0x19de51182804640,0x8c26b439e651d20,0x7c26b4322148140],[331,12871,1068,38,1312,1060,960,26,952,18,10,2,21,5,711,13,29],[]),
(0x12d011582138820e07c031c29c4bbffff000000000,[0x8a0592233038e0,0x390430bd13348a0,0x539ed849734c580,0x195825926d33d00,0x4b6088b15273d60,0x104702c8d3010e0,0x20e617a0cc2b4e0,0x11d121c49301420,0x536134c96e645e0,0x98e4b221e269d80],[8779,8775,38,6,2,328,324,1568,1080,1792,8767,320,61,2236,2048,1948,1684,2176,1432,1936,707,1420,1680,69,1440,2304,9,2204,708,1676,1428,65,960,1340,29],[]),
(0x1306114c212c8226076034c2cc3e3ffff000000000,[0x1883203c9329cc0,0x53dd06b2335c920,0x808329c5144cc0,0x199a7921ec14ca0,0x39a2580c0f0cc80,0x9dc58223322c00,0x541a76452e7c960,0x532325b9f34b600,0x1958769a7213d00,0x4ae536c1d163d40,0x980ee3220308880,0x82638a0eb238a0],[8779,8775,38,10,456,2,1408,196,1544,192,444,1672,2048,1824,1948,2328,2196,69,707,73,1988,2192,1792,61,1928,65,1984,2076,2312,1076,13,700,1684,1808,2176,1864,964,1560,840,2204,1944,568,41,708,2324,5291],[]),
(0x133011582138820e07c031c29c33bffff000000000,[0x104921c0b331c00,0x10613015c689e40,0x5496d839ec4ce20,0x19d0f11a6128080,0x545855c9306b9e0,0x20e617a0ed32ca0,0x3027029e4811020,0x411c598c4d0ac00,0x20d059bc4c3acc0,0x48ee0892689600],[8779,8775,38,14,560,1548,6,2,328,320,312,1420,2048,1792,1696,1948,61,703,1932,2176,1560,1684,1436,69,2092,708,1568,65,17,832,73,2096,2304,9,1068,956,8771,5291],[])]

set_option maxRecDepth 9999 in
private def da_19_17 : Ds := [
(0x70c2010a321e08318039807c570ffbdfef000000000,[0x1a205148910b800,0x8f39102532060,0x384d39106228100,0x18827910a034100,0x4c58473e6b83540,0x49073148310401,0x28c333984891000,0x83e6b2322148140,0x1889233813444e0],[331,12871,552,1480,548,10,448,440,2,38,1296,2184,2048,5,1944,41,1920,2200,1724],[]),
(0x71c2010a321e08318039807c570f7bdfef000000000,[0x1a205148910b800,0x49073148310401,0x3489338028188a0,0x1883241cd3010a0,0x18827910a034100,0x83e6a2322158120,0x315043bc520b400,0x40892338331c4e0],[331,12871,556,38,1296,548,448,10,440,2,5,42,29,711,21,1920,2048,25],[]),
(0x11b010b8207883c000f861c51c93bffff000000000,[0x106279121303d00,0xa1f30162490c40,0x804943e2391200,0x204cf382651a040,0x89f00226488e40,0x8871240c744c00,0x4b23392d5073da0,0x30dc1990eb434a0,0x526725c58e6c1e0,0x20ca09bccd0b040],[8779,8775,38,14,560,1548,6,2,328,320,316,1420,2048,1920,1824,1688,57,1564,1812,703,2176,45,69,1556,836,65,1432,1436,2360,9,2304,712,1676,1092,960,41,1720,5291],[]),
(0x11a810ac207883c000f861c54c95bffff000000000,[0x4672c0d244c40,0x4483c4b3240c0,0x4c52485144c60,0x541b1639eb94d20,0x541a05c92e7b220,0x180272090f34ca0,0x5496e7b22d84d20,0x995633b44e230c0,0x418e42c4530b800,0x532257b92b941a0,0x7c9638b1b34c140,0x4d073148310401],[8779,8775,38,2,200,1436,944,1556,696,192,1920,1824,2048,1688,2316,703,2192,1820,1416,2324,61,1684,1932,2176,1548,836,69,5,456,2304,1680,1080,2056,1424,1544,320,2200,1676,2076,1340,41,1816,1092,1468],[]),
(0x127010b8207883c000f861c51c63bffff000000000,[0x8867240af04d00,0x53dcc8c9734c1a0,0x39a03914530b800,0x199e7214530b400,0x53dc38b1b24c160,0x28dc0990cc434e0,0x11cb21c0c804c20,0x3082304d123c480,0x994881b84d3acc0],[8779,8775,38,14,560,1548,6,2,328,320,316,1420,2048,1920,1824,1688,57,1564,2176,1932,1812,703,1676,69,1820,952,1684,1816,1088,8771,1860,41,9,820,1556,1336,1428,73],[]),
(0x12b010b8207883c000f861c51c53bffff000000000,[0xc46204f32bd00,0x8c0d244c0b13820,0x940af3a44e0b000,0x104a801c9234c60,0x8870244e604d00,0x21de6194530b000,0x311c098cad3ad00,0x827243ce311200],[8779,8775,38,14,560,1548,6,2,328,320,316,1420,2048,1920,1824,1688,57,1564,2176,2324,1932,707,69,1676,1820,53,1556,2304,968,73,1860,9,2332,1432,65,820,1336,715,572,29],[]),
(0x126810ac207883c000f861c54c65bffff000000000,[0x92481c4ef04cc0,0x539ec8c1b25cd20,0x80931c0af408e0,0xa1e61447324000,0x188a03bd0c0cc80,0x218a81c4530b400,0x41cc02c0930b840,0x21e70987324440,0x4ae486460f73540,0x302651848744840,0x539f38b1706c920,0x4d073148310401,0x4bdc06454b93600],[8779,8775,38,2,200,1440,1092,1564,960,188,2048,1688,1920,1812,2316,707,2192,1544,836,1820,1428,61,1932,69,2176,5,1936,1816,1556,1416,316,2080,1676,65,692,1680,1968,1824,1548,1684,456,1348],[0x1f39460d62d2a70c41014863a003678201,0x1f39460d62d2a7148311cc808003a78203]),
(0x11b010b820788330033861c51c93bffff000000000,[0x1062791a0f04d00,0x10470244f301900,0x539f34b22d92e00,0x804943e2691600,0x8872240a704d00,0x4b60673d7253220,0x311e728c530b400,0x52e538359173d20,0x4d073148310401,0x541a073e4c4ae20],[8779,8775,38,14,560,1548,6,2,328,320,316,1420,2048,1920,1824,1688,1564,2096,1804,61,703,65,1556,1944,836,2304,1608,73,9,2180,712,960,41,828,1352],[0x1f094e2c4adaa71c862840312002e78201]),
(0x12b010b820788330033861c51c53bffff000000000,[0x905304911cce0,0x539f34b22d92e00,0x104921bce604ca0,0x11ca3004d344880,0x541a073e4c4ae20,0x8a5301a0579e20,0x4b60673d7253220,0x3a060240b313820,0x53dd25b22d84d20,0x4d073148310401,0x536137b9925c520],[8779,8775,38,14,560,1548,6,2,328,320,316,1420,2048,1920,1824,1688,1564,2324,2176,57,2096,9,703,69,1556,836,1968,2304,1944,65,1864,700,61,1676,2228,960,1820,73,1736,1348,968,1472],[0x1f28c2696b16a714e62040312003078201,0x1f28c2696b16a715072040618803878203,0x1f28c2696b16a720e62906208003c78207]),
(0x70c2010ac206c8318039864c54cffbdfef000000000,[0x418711488709400,0x8a533910628060,0x41c701488609400,0xe53410c538820,0x4c58473e6b53600,0x9a078940f24d00,0x388602991324820,0x892687c0ca0a400,0x49073148310401],[331,12871,552,1480,548,10,440,436,2,38,1296,13,1800,200,711,2176,41,2096,2232,2108,1944,1820,1924],[])]

set_option maxRecDepth 9999 in
private def da_19_18 : Ds := [
(0x70c0610ac206c8318039864c54cffbf9fc000000000,[0x41070144e60c800,0x194040c8e244cc0,0x188273480444ca0,0x414e09044624c60,0x8070144e644c80,0x10d0d230c72ce40,0x9a02015133bc80,0x541a05cdec4ba20,0x3a0401c0ce0c880,0x394861a0530c800,0x41e2280c2e24c00,0x40c92062899de0],[459,12871,38,164,2,10,440,436,1280,432,1800,1940,1672,13,2200,584,1944,188,1860,2192,1936],[]),
(0x70c0e10b820788330033861c51cffbf1f8000000000,[0x19825148043cd00,0x121e7340b30c400,0x21db392185199c0,0x8a8d07a44d0ac00,0x2986223d130b400,0x398851a0530c800,0x82a607a42c8ac40,0x7c44b0b60654d20,0x1901209cc22cd00],[587,12871,38,292,6,2,1280,14,560,568,1548,564,1804,1944,1676,2200,2080,1092,9,1564,820,1968,828,1824,1940,1820,1480,1600,700,2184,8887,324,2056],[]),
(0x71c2010ac206c8318039864c54cf7bdfef000000000,[0x418711488709400,0x49073148310401,0x10cd30488829c20,0x41c701488609400,0x31c3310d0591000,0x5a54473e6c83620,0x204a83406f04ce0],[331,12871,556,38,1296,548,1088,828,10,2,13,42,5,21,711,572,29,2232,1944],[]),
(0x71c0610ac206c8318039864c54cfe3f9fc000000000,[0x3a0401c0ce0c880,0x52c2d032337c120,0x186403944444cc0,0x10640410e334ca0,0x314070c8531a080,0x28c3304844320e0,0x808b43e6589a00,0x188ae331133b640,0x4105331c2504860],[459,12871,12867,42,38,164,2,1408,10,440,432,436,5,13,2192,584,2208,1940,1800,196,2064,2080,1936],[]),
(0x71c0e10b820788330033861c51cfc3f1f8000000000,[0x3064040893194e0,0x4120538c530b800,0x311e728c530b400,0xa044300b13cc60,0x5400e7c58158920,0x52c4d0b2337c120,0x5260158dec03840,0x29ccc40e6020a40,0x21da8619c51ce40],[587,12871,42,38,292,1416,14,560,2,6,1548,568,564,1408,9,2208,2076,1676,1944,1804,1940,2080,2200,944,1732,1684,17,692,1596,45,1600,1476,1608,2056],[]),
(0x70c0210ac207883c000f861c54cffbfdfe000000000,[0x218a81c4520b400,0x104881c0af38240,0x219e7194520b400,0x184051490734c80,0x9500218f314860,0xa27240cf0cd00,0x4c5806c26b539e0,0x314f34345223860,0x545805cd2e7b600,0x4c1a05cd4e7b220,0x49073148310401],[331,12871,40,1480,36,1088,572,1280,38,21,711,200,2192,2056,2052,1928,1936],[]),
(0x70c0610ac207883c000f861c54cffbf9fc000000000,[0x218a81c4520b400,0x11c060c89328d00,0x314244480314ce0,0x8440b0b9f352120,0x1120508d133bc00,0x120a321c3334800,0x49073148310401,0x4bdc06466b53600,0x299133b4321b880,0x382432044534d00],[459,12871,38,164,2,1280,1088,572,836,2208,1676,1932,1688,1824,1928,1684,1548,188,436,1936,1812,1816,1680,316,2056,960,1556,320],[]),
(0x70e0010cc203c81e0087870c4ccff9feff000000000,[0x290e8344520b800,0xca609c9392040,0x10c13312470a0a0,0x541a85cdec8b920,0x398a8240520b800,0xa0a624053044e0,0x18185104d393ce0,0x80832bcc814640,0x49073148310401],[331,12871,1064,1480,1060,26,960,952,18,10,2,1312,2176,38,200,29,2072,1928,2192,1920],[]),
(0x70c0610cc203c81e0087870c4ccffbf9fc000000000,[0x398a8240520b800,0x28c13248223a0c0,0x188120b4d323ca0,0x31c32038732c080,0x114861a03204ce0,0x80832bcf344440,0x38a0530c130b100,0x4bdc15cd4d83220],[459,12871,12867,38,164,2,26,952,944,1280,18,10,2072,1088,1816,1928,1096,1560,2192,1856,711,1724,1600,2208,1988],[]),
(0x70c0e1198207883c000f861c19cffbf1f8000000000,[0x320430c8043cca0,0xa22411cb334000,0x3a0613101214ca0,0x1120608d0f04ce0,0x218330484740ca0,0x115e7098931c400,0x3920540c530b000,0x2201211873384a0,0x545806c1eb4ba60,0x3920540c520b000,0x8a92084c2b7b840],[587,12871,38,292,6,2,1280,30,22,14,836,1088,572,1564,1684,2096,1548,49,1820,1972,1676,2232,1736,2184,711],[]),
(0x71e0010cc203c81e0087870c4cc7f9feff000000000,[0x290e8344520b800,0x8cc891c8514c00,0x49073148310401,0x192530202729840,0x80832bcc814640,0x398a8240520b800,0x525738b10d839e0,0x201120947114cc0],[331,12871,1068,38,1312,1060,960,26,952,18,10,2,29,13,711,21,2192,1928,2048],[]),
(0x71c0610cc203c81e0087870c4ccfe3f9fc000000000,[0x398a8240520b800,0x1864021c4544cc0,0x5a82d032337c120,0x410a110cd23cc00,0x386402a06624c40,0x31c651065320100,0x400902be6308a20,0x49073148310401,0x10c120b09333ce0],[459,12871,12867,42,38,164,2,1408,26,952,944,18,10,2192,1088,5,1096,2072,2208,1732,1680],[]),
(0x71c0e1198207883c000f861c19cfc3f1f8000000000,[0x306403886824ca0,0x52c4e0b60f8cd20,0x4187338a4128080,0x3920540c530b000,0x299023c47303820,0x8250b3a84e0b000,0x5aa024ce2e0b000,0x3110538c530c800,0x3990128e6414800],[587,12871,42,38,292,1416,30,1072,22,14,2,6,1564,572,820,1408,9,2196,1932,2076,1820,1572,45,1704,1548,824,564,1684,17,1720,9007,1736,2184],[])]

set_option maxRecDepth 9999 in
private def da_19_19 : Ds := [
(0x71c0210ac207883c000f861c54cff3fdfe000000000,[0x218a81c4520b400,0x219e7194520b400,0x49073148310401,0x184051490734c80,0x41883288f30c800,0x104881c0af38240,0x390b330c2244800,0x525a05c26e8b1e0,0x9e32008d024d00],[331,12871,44,38,1280,36,1088,572,29,42,21,711,25,13,2080,2076,2052,2056],[]),
(0x71c0610ac207883c000f861c54cfe3f9fc000000000,[0x218a81c4520b400,0x52c2c039f14ce00,0x11c060c89328d00,0x20e40104c544ce0,0x11a40404a41cce0,0x2a0d319041900e0,0x49073148310401,0x4461c4b343c80,0x4c02e032225bd40,0x118280487339480,0x286403a0c314c80],[459,12871,42,38,164,2,1408,1088,572,836,5,1932,1928,824,1936,61,2056,2208,2192,188,960],[]),
(0x4110f86402107827006383e07fcbc37fbf000000000,[0x895a440c520b800,0x114d33c4201a080,0x9426c339e449540,0x88ab234e88cc00,0x45073148310401,0x4bdc664e0d52e40],[327,12875,2364,808,1604,804,960,18,14,6,2,2316,1304,38,2060,715,832],[]),
(0x4210f8e402107827006383e05e0dfb7fbf000000000,[0x895a440c520b800,0x112260806544ce0,0x45073148310401,0x94269339e551160,0x2090509c7389800,0x21a2828c5009c00,0x7b0c99b60058940],[327,12875,2364,812,38,1304,804,960,42,18,14,6,2,1920,9,1664,715,2320,21,33],[]),
(0x70c4010472087820e07c05e06e0ffbbfdf000000000,[0x4105101641198e0,0x10253414c321c20,0x385133104019640,0x5458573e6d4ae00,0x30c500164141c80,0x2c2687c4ca22460,0x1983003d1221ca0,0x545855ce0e7b520,0x49073148310401],[331,12871,680,1480,676,14,576,572,6,2,38,1300,2188,1792,9,584,1664,2232,1932,2228],[]),
(0x70c3010472087820e07c05e06e0ffbcfe7000000000,[0x2a0811c846040e0,0x38a43310a104d00,0x11643011013ccc0,0xa072008a43ccc0,0x39440320930c860,0x2167131e01189e0,0x8bc8b1b61349d40,0x1c66783d0a2a480,0x49073148310401,0x8c1454a1ee22c60,0x53dc46460d4ae60],[459,12871,12867,38,548,14,6,2,312,304,1292,308,2072,1792,9,1536,712,1824,711,1692,2068,1732],[]),
(0x70c0e107820b88270063851c61cffbf1f8000000000,[0x214470c80344cc0,0x121e381c110ccc0,0x394861a0530c800,0x19412090e244cc0,0x83c4b0b22654d20,0x218f340a4028460,0x49073148310401,0x53dc15cd2d8b200],[587,12871,38,292,6,2,1280,18,14,688,696,1548,692,1804,1676,2080,1948,1092,1968,2204,1724,1608,9,832,956,2228,1704,9003,1832],[]),
(0x71c4010472087820e07c05e06e0efbbfdf000000000,[0x4105101641198e0,0x204432c8063cd00,0x49073148310401,0x1c85105121ccc0,0x30c500164141c80,0x1983003d1221ca0,0x5a9854c66d7ba00,0x29222998ef44060],[331,12871,684,38,1300,676,1088,956,14,6,2,9,25,711],[]),
(0x71c3010472087820e07c05e06e0f3bcfe7000000000,[0x11643011013ccc0,0x39440320930c860,0x11472080e444cc0,0x3124228c2743c00,0x52c6e2360f8cd20,0x308934486029c20,0x3910628c530c400,0x5248e1b2335be00,0x49073148310401],[459,12871,12867,42,38,548,1424,6,2,308,304,14,312,1664,1420,17,9,1536,1940,1792,2196,712,2068,703,1988,1736],[]),
(0x71c0e107820b88270063851c61cfc3f1f8000000000,[0x18a40284d3410e0,0x5260158dec03840,0x105287ce0a02e20,0x1950c38242204c0,0x19412090e244cc0,0x4c60d03dc258540,0x4a9626c00e7b220,0x5a66e7c582501a0,0x49073148310401,0x2910d31e6018a40],[587,12871,42,38,292,1416,18,14,688,2,6,1548,696,692,1408,9,1804,1676,21,45,2080,1948,1560,324,69,1608,1092,1968],[]),
(0x13a011b020f082e0047843c13c17bffff000000000,[0x18408308b13cc80,0x4c5805c9ed53a00,0x545925b9f383520,0x1040819c932bcc0,0x21dc361a6b434a0,0x82489c0b11bc40,0x18a257a2500cc00,0x536137b9925c520],[8779,8775,38,10,6,2,456,452,1568,448,2048,444,8887,1920,1436,1816,57,49,2304,703,53,1684,45,2176,13,1552,948,1968,1564,836,2360,65,1556,1336,712,17,8767,956],[0x2728c1ee6b16a4a0e62906208003e7820f]),
(0x111b0a0b8c0780e000c3851c7fc939feff000000000,[0x7924628c4e0b400,0x39025100687ccc0,0x1050f3cc0520cc0,0x44a2584c0a12420,0x4c5a864e0e92d40,0x7922530c4e0ac00,0x8044321f31c4e0,0x525a86466b93a00],[319,12875,1064,1596,1060,14,568,564,6,2,38,1312,2304,316,715,17,1812,1684,2324,2048,53,2360],[]),
(0x7101e11b020f082e0047843c13cf83ffff000000000,[0x214e334c1213420,0x188b1240d30a000,0x1896889e130bc00,0x10c0f0cd668a200,0x39503310530c800,0x2a1a371e7233080,0x10de859a110cc00,0x2926d4198391dc0,0x21dc394d0d330a0,0x21dcd4198228240,0x10d667a23304020,0x2999321dc8905a0,0x1048f29e661a000,0x2a1a33cc3233080],[12871,12867,38,18,10,6,2,692,1680,428,1408,715,688,696,1552,2080,53,1808,1948,948,1856,1708,1080,45,1732,1688,2096,836,1724,1580,21,73,1352,8879,61,1736,711],[0x2538c1ee6b12a5a0e62906208003e403d0])]

set_option maxRecDepth 9999 in
private def da_19_20 : Ds := [
(0x70c0611b020f082e0047843c13cffbf9fc000000000,[0x38c5340646200a0,0x822784c4a1a5e0,0x408a41983204ce0,0x10253304a819c80,0x402531048728cc0,0x18248384a234c80,0x541a05cdee8b120,0x4c5805ce0d539e0,0x29dc36a08c94cc0,0x891812a92838060,0x4de6804491aa20],[459,12871,12867,38,164,1284,18,692,688,10,2,444,1280,1680,1552,1948,1808,2184,1860,456,2056,703,1724,1600,21,1080,1928,192,968,1732,2096],[]),
(0x70c0e119820d882b0053849c19cffbf1f8000000000,[0x206401891329cc0,0x115478a1f30c000,0x3148819c530c800,0x10023298f124d00,0x4bdc25ce2d53200,0x9e888e092a820,0x2198571c6d44e40,0x288911c0d30a000,0x20e6c31dc268640,0x1040a2cde689200,0x395133105208c00,0x100f034d03090a0,0x545805cd2e7b600],[587,12871,38,292,6,2,1280,14,560,568,1548,564,1804,1948,1676,1860,2096,2080,948,2196,1856,836,2068,9,1688,1940,712,1596,316,1572,956],[]),
(0x70c1e11b020f082e0047843c13cffbe1f0000000000,[0x18a0651e2f0cc00,0x2a26e3998320a40,0x188af244f309800,0x19048004e9328a0,0x4c1a35cdee8b140,0x39503310530c800,0x82287ce0a1a440,0x53dc36c26c4ae20,0x2926e3a1a660e40,0x185e65026914220,0x2926d4198391dc0,0x10d85081093c080,0x2166e39983921a0],[12871,12867,38,18,10,6,2,420,8875,692,1680,688,696,1552,1280,1828,1948,1808,13,948,2200,715,824,1860,41,1596,21,1600,1568,1736,1080,65,2228,69],[]),
(0x71c40119820d882b0053849c19cefbbfdf000000000,[0x3122590c4e0b400,0x20248094c23cc60,0x302679144341020,0x4120590c4e0b000,0x4a9f35b8ac83620,0x38404289131bcc0],[331,12871,684,38,1300,676,1088,956,14,6,2,2176,328,1428,17,9,2232,2228,711,33,29,1804,25],[]),
(0x71c0611b020f082e0047843c13cfe3f9fc000000000,[0x110133c828198a0,0x1c68088af34c80,0x408a41983204ce0,0x402a7ce2358920,0x52c0e0b60f8cd20,0x314731209209c00,0x262b701a353d81],[459,12871,12867,42,38,164,1412,18,692,688,10,444,2,1408,1680,5,1928,1808,2056,1552,21,456,2184,13,1692,956,703,192,1724,1816,1096,12863],[]),
(0x71c0e119820d882b0053849c19cfc3f1f8000000000,[0x89255022b84de0,0xa0788dea2a420,0x38c460c813410a0,0x8227824ab7a840,0x199852480d3b900,0x5c40e7c1a150920,0x105310154478e00,0x4c60d03dc258540,0x2205209c602ccc0,0x825425a22e0b000,0x221a571c6c34e40],[587,12871,42,38,292,1416,14,560,2,6,1548,568,564,1408,9,1948,1608,45],[]),
(0x11b010b8a078810e0bc061c51c93bffff000000000,[0x1064681e3343800,0x104921c4b341800,0x2a02613cf31c880,0x219855a1a71cde0,0x1956261a6d3bc80,0x52e4d83dd34c580,0x33c4d42cb31c480,0x100f12a1c3090c0,0x20da899dec32ca0,0x88d0248f341400,0x72e478b20d54d20],[8779,8775,38,14,560,1548,6,2,328,312,1420,564,1792,1952,703,2176,1564,2324,45,1432,69,1676,2228,1472,12867,2304,2364,940,9,692,2352,1476,2336,828,1600,33],[]),
(0x108f902720d882b0053849c760dc3ffff000000000,[0x190510c8d3414e0,0x826c11567811e0,0x10607619f32ac00,0x20e2291a6d3b900,0x21dd3895a81c8c0,0x732306c96351120,0x5322f741b25cd20,0x2a1e381c530c800,0x39032144a61cd00,0x2a183810530c800,0x52e5373e2c4c1a0,0x62dee9c1a048540,0x104a804cef1b080],[8779,12867,38,14,584,6,2,1408,304,1676,1088,1588,568,1804,1948,2324,1432,703,73,2316,1536,300,1840,45,1824,948,1856,1476,2368,2364,1972,2356],[]),
(0x10f1904720b88270063851c6e0c3bffff000000000,[0x104d304a077a180,0x88b2240e604d00,0x4148619c530c400,0x88af430e3010c0,0x888f2c8c83cc00,0xc8c910207621e0,0x104b01bd0734c00,0x4b9f3646125b540,0x400450b8d024860,0x736725c58351120,0x4d073148310401],[8779,12867,38,18,14,684,1420,6,2,304,692,696,1676,1536,711,2304,73,1432,1804,1692,2356,328,1712,1824,2368,2364,21,1476],[]),
(0xcf1904720b88270063851c6e0ffb0f87000000000,[0x104902c8c744c00,0x20d2251e71334a0,0x300430a4ec23ca0,0x7c19234c0a12420,0x2914849dd38b460,0x291474a1ae8cc60,0x408e50047334880,0x40024138d02c860,0x41dc1888931c8a0],[12875,12867,38,18,14,676,1292,6,2,304,692,711,1536,696,1676,2084,1692,1804,1304,21,41,328,57,1348,2080,1956,1724,53,2368],[]),
(0x308f902720d882b0053849c660dc3ffff000000000,[0x190510c8d3414e0,0x29c430c81343c80,0x105e861a0b2cc00,0x3a032144a620060,0x221a58c8d33b860,0x18430b8ab23100,0x539ed845934c960,0x3906244cd10c800,0x21dc588a4644c60,0x40404114703ccc0,0x300440b50c1ace0,0x4c32cce223100,0x21dc58c8d343460,0x1156464cd00bc00,0x880b2cd8881de0,0x8a1a691dc91a880,0x115667a1900cc00],[12875,12867,38,14,6,2,300,1408,564,1676,568,703,1804,688,2324,1476,1432,25,816,1592,956,1824,49,1840,1948,1864,1856,1088],[])]

set_option maxRecDepth 9999 in
private def da_19_21 : Ds := [
(0x50f1904720b88270063841c6e0c3bffff000000000,[0x2142d144d31a0e0,0x89e861e1334800,0xc8c910207621e0,0x330901bc4d0ac00,0x20cc829c3303440,0x88c404d0c1c0a0,0x394861a0530c400,0x148d3005e762200,0x300450acec1c080,0x2147371d618a1a0,0x20db32a167899c0],[12875,12867,38,18,14,684,1420,6,2,304,696,711,1536,1088,1972,1824,1692,1712,53,1804,21,968,1432,25,2104,2364,820,9,1560,816,33,1840,69,2372],[]),
(0x1110f904720b88270063851c6e0bc3ffff000000000,[0x104af240f332000,0x2c4ce235071ce40,0x380430b4cb2bc80,0xc0ec1196804de0,0x2a1a68c8f31b880,0x105e861e1332c00,0x214510c8f319900,0x2a0821ccce0c400,0x539f1649734c1a0,0x1066b3018579e00,0x6b8ec8c96448d40,0x1a186214520b800,0x389a19808b2bc60,0x4d073148310401],[12875,12867,38,18,14,692,1676,6,2,300,1408,696,304,711,1536,1804,2080,1712,1692,49,73,2328,69,1088,2104,1476,53,9,57,1724,816,1464,1436,1736,1472,41],[]),
(0x410f01087a04781700a386e05e0c3bffff000000000,[0x21430144e644c60,0x41643390530c000,0x41825144131bc80,0x1041379da692180,0x2c0c78b90b1cc80,0x219a7194510ac00,0x52e506c58f4cdc0,0x380231390c248a0,0x4b2275c94d83dc0,0x806f24d0531c40,0x20cab3c668819c0,0x3044302d0f234a0,0x549686c22e4b1e0,0x4b9f38b1525c1a0,0x4d073148310401],[12875,12871,38,18,14,684,1420,6,2,304,1536,696,308,707,1664,1804,1952,2096,1564,1688,61,45,2228,1844,1088,65,2120,21,952,49,2336,1820,836,1964,41,1992,2116,2364],[0x1f28c2696b16a720e62906208003278300]),
(0x108f862720d882b0053849c7fcdc3b1d8000000000,[0x8927521f3040a0,0x21c520c4b319900,0x284cf424e311000,0x10527519eb2cc00,0x4bd720158250600,0x248cd41dc58cc60,0x4a84c04973815e0,0x19dc58864d21900,0x19a403b8ad24500,0x5244c02ca184de0,0x5496564d2d7ba00],[8779,12867,38,14,584,6,2,1408,292,1676,1088,1332,568,9,1948,1804,1828,2340,1280,711,1432,41,2336,2368,17,300,2324,21,1476],[]),
(0x1060e1887b04781700a386e04e0bc3fef8000000000,[0x21430144f319900,0x9b379d2c59820,0x2a240818f31c480,0x39566190500b800,0x39488198530c800,0x41526190510c000,0x89e76acc904d80,0x3c2a4996868980,0x2c4e68490e24c60,0x30ca12351204440,0x1c4f3819c592080],[12875,12871,18,14,6,2,300,1408,696,292,703,1804,308,1152,2328,1208,1436,944,9,1664,2200,840,1820,2228,707,940,1720,1468,53,2372,1472],[]),
(0x1120e1887b04781700a386e04e03c3ffff000000000,[0x190113a242304a0,0x290500c4f341860,0x1c4e9291c881a40,0x29e33191c682240,0x1196479c1343020,0x4002311cb322cc0,0x290c71b8520c400,0x32025144131bc80,0x2c0d31b91221e20,0x104cb04de569180,0x88733bca832c00,0x1041369de661160,0x1016579a6c0b500,0x20cb33c5c891a00],[12875,12871,38,18,14,6,2,308,696,1804,1988,944,703,2092,1688,836,1464,1820,1664,29,1440,9,45,2228,820,952,1340,2208,21,1472],[]),
(0x4110e607898478170083861c6e09c3ffff000000000,[0x290d091da8181c0,0x1048f2c4d301d00,0x1c0c9291a891dc0,0x88912bce644c00,0xc4c91018859de0,0x7b2668ac4a0a400,0x2c8f31b50e21a00,0x5b13098578d60,0x29c6124d0e04040,0x1920e29a67921a0,0x41c440c0d31c4a0,0xa6f09a2559180],[12875,12863,38,18,14,6,2,304,692,1676,711,1084,1592,1820,1972,1688,25,1536,57,1708,9,1464,1560,45,828,1096,820,2080,1840,1992,1728,12859,2116],[]),
(0x10f0a13886b8808e0dc031c7fcc3a8f47000000000,[0x88b2240e604d00,0x21e6628c4a0a400,0x22ced28d53499e0,0x1958859da9229e0,0x53cac2497369d20,0x38141488b124860,0x8a0691dc804e20,0x21528534f31ade0,0x19dc62144a0a400],[8779,12871,38,18,14,676,1420,684,6,2,312,692,1676,1792,703,2304,73,2340,1432,1292,41,16963,9,21,1472,1088,53,328,2100,715,61],[]),
(0x11360a17086f0801e0f8023c7fc27a1f0f000000000,[0x291407a12d3acc0,0x214e334c0a12420,0x18404120b33c0c0,0x29daa2196878120,0x795484996d3cc80,0x7a90c2a5a721960,0x29128534eb34de0,0x104c800cf22cc80,0x1026e1864682220,0x1824871e1314420],[12875,12871,38,18,10,6,2,676,8875,440,692,1680,684,1424,1792,41,1828,1296,703,1336,13,1088,2080,2328,840,21,940,29,715,1604],[]),
(0x1330215841380e0e063829c7fc339f0f8000000000,[0x645a05c94e83d20,0x31c050887024d00,0x5240c13a1392220,0x100ca0c64581d20,0x945a064d2e53e00,0x298440bc131c8e0,0x3166021c2343c40,0x192617a0cb3b8a0],[8779,8775,38,14,564,1676,6,2,292,328,320,1420,2048,1280,703,1824,2328,9,2204,2076,1812,2072,2176,1804,65,1696,69,2304,2108,840,1948,41,1736,960,1992,8771,73,12863,33,1852],[])]

set_option maxRecDepth 9999 in
private def da_19_22 : Ds := [
(0x1330215841070e7007c029c7fc3398ec7000000000,[0x887223cb301cc0,0x8813795c791a20,0x22cad1a20754d20,0x4aa086957223060,0x191534996869600,0x4a86c2496584da0,0x636334bd5074960,0x8c9c2615e902820,0x100ee321e399420],[8779,8775,38,14,548,12863,6,2,328,1420,324,312,1792,1292,2076,17,1696,65,2176,2072,41,2304,707,73,1436,2340,1312,1676,1068,2060,1300,1348,956,1608,1964],[]),
(0x12b0207840b80e700a3861c7fc5398ec7000000000,[0x525a87157223060,0x1a2662144a0a400,0x388921bcb309800,0x821211e667a220,0x2156e4354399920,0x20440a4f11c0a0,0x525a8715731c880,0x53872230b34ada0],[8779,8775,38,14,548,12863,6,2,328,1420,324,320,2048,1292,1820,17,1688,2176,41,2084,2304,1312,2212,9,65,1676,69,1804,707,1092,956,832,1836,1736],[]),
(0x13a021b040f00ee0087813c7fc1791e8f000000000,[0x221c051d2b334a0,0x10c060a0b3240e0,0x219b37212b29d40,0x1c661049343ca0,0x72e4664e2d53d20,0x62e468394d4be20,0x10408198b3244e0,0x641ca7a66b945a0],[8779,8775,38,10,6,2,456,452,448,1352,1696,1304,53,41,444,703,1300,2340,2304,2048,13,2176,1808,2232,1816,1312,1296,1820,1060,17,21],[]),
(0x70c1e21b040f032e0087813c23c47be1f0000000000,[0x2acec221c668240,0x609189e88cd40,0x219a0921cc2ace0,0x2a1c0934cc3ac80,0x4c518913244e0,0x2b4cb221d391d80,0x4e307a92310401],[12871,12867,46,38,18,10,6,2,420,8875,684,696,1808,692,1680,21,1572,1552,49,13,1280,1324,2080,2200,952,1828,41,715,1600,1852,1728,1860,2332],[]),
(0x44f028873047c1700a384006e0bc3ff87000000000,[0x9af3a16609240,0x29003088c83cda0,0x188e62902d44c00,0x35073148310401,0x105669219301de0,0x41a43794530c400,0x2390d824f12cc60,0x1026d79d925a020],[311,12875,2372,18,14,704,2108,6,2,1536,1332,2304,2188,715,1920,9,2236],[]),
(0x88c642334893a0a708003fc6b0b6339cc000000000,[0x121cf240e519a40,0x88c019dd3220a0,0x714691289009800,0x15c820cd338440,0x1b9051189109c00,0x1b9061148f09c00,0x40e331164681de0,0x39073148310401,0x10cd243e6781620,0x1920011cb244cc0],[315,12875,440,10,1696,452,2,176,172,5,2312,13,715,1076,17,37],[]),
(0x44b828633113c25806982003b0ce3ffa3000000000,[0x414671488e0b400,0x134ee2162118100,0x19db32904809800,0x2046c2bd07019a0,0x4142311893034e0,0x35073148310401,0x95ed3ac9234c00,0x9a4d3ad132bc00,0x21c401bd1134c20,0x808642c6c6cca0,0x41c65148930c400,0x4124d3b0b30c400,0x1962d3b89314100,0x299c76c10b1a840],[311,12875,10,452,2,188,448,1332,2304,2184,2192,13,2056,1920,715,5],[]),
(0x894642634893a0a708003fc6b0b62b99c000000000,[0x121cf344a41c8e0,0xdd32204729820,0x7186c1249009400,0x18513338e510080,0x71c6b1288f09400,0x40e331164481de0,0x816561d2474d40,0x18a1341e45899e0,0x1a1d023cd129c40,0x9564518133a5c0,0x9c08f3445243060],[315,12875,440,10,1696,452,2,176,172,5,2312,13,1152,2056,715,1928,1172,1076,25],[]),
(0x897042784887a08f08003fc6e0bc28f87000000000,[0x4d17218710e40,0x194ee0826612080,0x31e6313904080a0,0x39073148310401,0x7158430c500a400,0x291467a1271ce00,0x1003361e4e59a20,0x292074a15379860,0xa4e899730a180],[315,12875,2364,1076,1696,18,14,704,676,6,2,1932,21,2116,2304,9,2176,2060,1964,715,2216,25,2096],[]),
(0x45b028b83078c330033801c61ca3bff27000000000,[0x104921bd1329800,0x1b48a3b125599c0,0x21d936a165199c0,0x19c2b13406220a0,0x100c40a0f12cc60,0x20dd36952859d80,0x1b4092b8c821d80,0x1041343e4581a20,0x22d091b0f3695c0,0x13d12340b30c400,0x190a26cc0b3b0c0],[567,12875,14,548,1164,6,2,568,560,328,556,1076,2208,1420,1944,1468,703,1548,17,1864,1820,1920,836,1436,2348,1956,1556,1804,700,1428,960,2080],[]),
(0x46b028b83078c330033801c61ca3bfea7000000000,[0x6ac6a2492571d80,0x1163301de891820,0x2219369d25199c0,0x190f3309a028500,0x29a487904c0cc00,0x148c77c0b30c400,0x29c60249130ac40,0x6b8c74ad0c1a880,0x31503390530b400,0x88901c4f301900,0x653121e589e00],[567,12875,14,6,2,568,560,556,1804,548,1548,17,1436,2324,1824,1164,1940,2224,952,2332,1184,715,712,2304,1216,1212,1860,2200,1092,968,33,1472,2052],[]),
(0x466828ac3078c3c000f800c61ca9bfecb000000000,[0x68dc43b10b348a0,0x218a81c44d0b000,0xa2443c47334000,0x11203414e903420,0x405a4180e62cc40,0x111a02850734c60,0x1900d0b05333ca0,0x405a02986714c80,0x688f31a4c522d00,0x38a481c0d302c20,0x11426035033cc80,0xa242340733c400,0x19d8232c936c8a0,0x9206144f343c00,0x35073148310401,0x691c3430e92a8c0,0x1208138cd32b400,0x69d8232c8a1b8a0,0x6a166138693a8a0],[439,12875,2,1092,960,572,2332,2192,548,21,9,2080,20791,715,2076,1824,1816,2176,1932,2316,2056,316,29,1936],[])]

set_option maxRecDepth 9999 in
private def da_19_23 : Ds := [
(0x47a029b030f0c2e0047803c43c27bfe2f000000000,[0x69dc0620cb2a480,0x18a4889e130bc00,0x3126929dc368900,0x10cb143cc70cc00,0x22193599ae494e0,0x6acca238e849580,0x40865004933c0c0,0x21dc06952b430c0,0x2310b31dc568120,0x69dd3224a861960,0x1186500493444e0,0x22180699693b8a0,0x89e8896121cc00],[12875,12871,10,6,2,712,8871,836,1428,1176,2212,696,1964,816,1816,45,37,695,1212,1948,1440,1168,1184,1856,956,1824,17,13,568,1552,456,692,53,715,21047],[]),
(0x88d242554833a01f08003fc7c0e632daa000000000,[0x7118512c720a400,0x2b90321c4f09800,0x9060438a734c40,0x715841ac510a800,0x2980811c6e0cc80,0x1b90511c9009800,0x40a260c0b21cce0,0x100730a4ae230c0,0x39073148310401,0x3a0a13480f14c80,0x9213199da4809e0,0x6c9484c66b7b200,0x8a15299da3815e0],[315,12875,952,1696,2332,708,832,13,1,1076,715,2204,17,2056,2180,2312,2196],[]),
(0x893842a3486ca0a708003fc6b0c9ac75c000000000,[0x314681488e0ac00,0x3b8030a8b012480,0x19848284ee04c80,0x39073148310401,0x804619dd3220a0,0x714671248f0ac00,0x381d31a0a608880,0x2a02203cd33c860,0x6c16854a697b220,0x8250a91da0985e0],[315,12875,1076,1696,10,452,444,428,2,13,2184,1928,2304,25,21,1948,715,2048,5,17,2076,1092,29,2324],[]),
(0x8a4642a34913a12700607cc5b0761b95c000000000,[0x389d320c0541820,0x31c640b853400a0,0x18a089163331de0,0x20a2204ee1ccc0,0x10c9043cf12ccc0,0x39073148310401,0x316531220479c60,0x6c16254a698b1e0,0x19a6f2224088440,0x6c16363e2992a60],[443,12875,12871,824,1676,2,168,1280,164,176,172,1672,436,10,1152,5,1440,1564,968,1408,1964,1536,1944,1180,1312,707,832,1424,444,1172,2348,2340,580,1212],[]),
(0x8b48435448cca07900187f070c998b6ab000000000,[0x301c2204e32c900,0x185c0119053cc80,0x29d00144ce0a860,0x2200e0a4b014cc0,0x8c04394d114d00,0x39073148310401,0x4105328cc0385c0,0x301c7404a224c60,0x288131b826220e0,0x3a0402bc8a0b8c0,0x40a0629c0a0b880,0x19a243c8b302c20,0x6c5215c1ea93260],[443,12875,2,180,1664,964,1088,828,584,2328,41,2316,1432,29,2196,45,1952,1416,2064,5,2188,2204,33,812,21,2080,715,708,1168,9,1184],[]),
(0x8b30435848b8a0f100387e061ca38cea7000000000,[0x887123ca83cc00,0x1062891e13015e0,0x314871a0530b800,0x39073148310401,0x118a8004f224c60,0x190130b848398a0,0x12223798103cc20,0x219537152819d80,0x30872240a804c20,0x102330a24581de0,0x8be723b44a0ac00],[571,12875,14,552,1292,6,2,308,1664,560,556,548,1548,1952,1420,2072,9,2204,2088,1164,712,1556,1604,1060,2196,1312,17,1468,1088,1428,711,956,2216,2348,328,1600],[]),
(0x9d002d4083c22990d8013c2cce1a2f2b000000000,[0x8047240b244cc0,0x40064094f114cc0,0x304680088e2cce0,0x2a0e3244530b400,0x289e620c0b3cc20,0x31dc4194530a800,0xa0e4018b314060,0x4c9426ba7063d60,0x940090b5c89c5e0,0x215233accf9b440,0x10e1031651b901],[8779,8775,2,200,1308,932,1176,832,188,824,2048,1792,1696,1560,25,1428,1936,5,2312,2188,1092,21,1712,564,1300,192,1160,29,2320,2176,1420,1800,707,1292,328,2208,2304,1920,1680,13,708,17,33,1304,2196,1168,703,312,1692,2072,1416],[]),
(0xa58022b088723310f0007c19cbc1a7d4000000000,[0x390280447334840,0x80642c9093ccc0,0x8c70947323d00,0x10d002b8ea24c20,0x40a0131c932c460,0x430ca234679c600,0x311a33c2712c900,0x7c9464c66b6ba00,0x8296aa2819981,0x74e424a8105b1e0],[8779,8775,2,200,1152,164,188,1312,1088,1076,707,1408,5,1568,1944,1792,2332,1172,1928,2320,836,1804,2208,69,1688,57,1436,2232,61,1164,1920,1808,560,2304,1300,680,2204,1288,9,2192,300,1940,25,1292,703,440,2108,33,1552,8763,2068,21,13,2368,948],[]),
(0xa68022b088723310f0007c19cbc197d4000000000,[0x1b913224500b000,0x20625100ce3cd00,0x411b38958751a00,0x444732344c3c0c0,0x398640051214ca0,0x304a4008ef1cd00,0x194280404924cc0,0x8296aa2819981,0x411a32b0d09a8e0],[8779,8775,2,200,1152,164,188,1312,1088,1076,707,1408,5,1568,1944,1792,2332,1172,1928,2316,836,2192,69,1804,2232,1688,2208,57,1436,61,2064,704,1920,65,25,73,1800,552,1164,2304,1416,2104,948,432,1696,8763,2328,29,1296,703,33,9,21,13,300],[])]

set_option maxRecDepth 9999 in
private def da_19_24 : Ds := [
(0x9c202d4080f22990c181f02ccf823d2b000000000,[0xd02284f134c80,0x19848290133b820,0x21cc513c730a400,0x825389d636a1e0,0x11a454382c1cc80,0x31dc1280931a840,0x40cc5144930b000,0x418a321c530c000,0x8a241ccab44800,0x18a3342cb20b000,0x262b701a353d81,0x7095298d2661560,0x10d2b205c691e60],[8779,8775,8771,1096,708,1300,704,956,824,1180,1568,1940,1420,2072,1976,29,1808,2232,2312,2180,33,452,1176,2176,13,1548,808,2308,188,5,17,172,73,1920,65,2076,1416,2316,1992,1664,2068,699,2188,1168,1076,1812,1668,1800,25,1816,2064,60,1544,1560,1948,21,576,1924],[]),
(0xaa8032c088723310f0007c19cbc156d3000000000,[0x443349132bce0,0x80e523d13144c0,0x8c06208ee44ca0,0x21d061c4530b000,0x3088143c732a800,0xde809cd3148a0,0x4404d1a8a499920,0x40da42b0c99c0e0,0x8155268de849a60,0x25073148310401],[8779,8775,2,200,1312,1060,1172,704,188,692,1792,1408,707,2324,5,1944,2204,1568,1928,2192,2316,61,1920,1548,1416,69,2116,448,2176,2072,1296,296,65,2304,1800,1436,568,560,25,1688,1692,964,1552,1164,9,21,2332,703,29,836,33,17,440,1808],[]),
(0xae0025c08632227096034c3b0ce11fa3000000000,[0x4e4188b334900,0x14243a073144c0,0x114613988f44c00,0x311679b8a90a800,0x1888643c332c0e0,0x72a4663e705c520,0x8262363e6e929a0,0x22023040d33b040,0x5ce29299a078540,0x8296aa2819981],[8779,8775,10,456,2,196,1160,436,448,444,1312,1792,1672,1536,703,17,2076,13,2216,1944,1168,2196,2056,65,1408,2332,5,1088,2304,1300,708,2176,1948,1852,1176,824,2312,2204,33,1684,1072,1928,2236,2240,960,707,29,21,2208],[]),
(0xae003680958227108383e031c5391e97000000000,[0x398031048f2cd00,0x88f1035e894e00,0x8c9e284da703820,0x415a39904c0a800,0x290e830c530b800,0x82259220d14ce0,0x10e1031651b901],[8779,8775,6,2,328,324,1312,1076,320,8763,1664,316,9,2360,2048,57,1920,2332,1816,2192,1172,1548,21,2304,703,1948,2176,1568,680,2076,65,1468,1176,73,2204,69,964,812,1300,29,1212,715],[]),
(0xa6802d408ac20f10f0007c61ca99972b000000000,[0x483344502cd00,0x11c23020932bcc0,0x924500873338e0,0x4a71bcd344440,0x5b5c763e6a94520,0x209032b8f302820,0x218a81c0530b000,0x415e33980d0cc40,0x4d073148310401,0x8296aa2819981,0x99d822a46d22cc0],[8779,8775,2,200,1312,1092,1180,956,192,948,1920,1792,1688,2332,1556,5,2064,2188,1416,708,21,2176,703,1428,1560,2048,1808,1160,1436,2072,57,1696,432,2304,1952,296,184,13,1552,832,1928,29,73,2196,1828,1548,1296,8771,69,1084,1948,33,576,1684,1300],[]),
(0xbc003d009b021e10b8023c43c2783e2f000000000,[0x20807184d32c900,0xc2411cd32b900,0xa065008f323cc0,0x19828008902cce0,0x1140708cd324500,0x9b10d3acca2a480,0x8296aa2819981],[8779,8775,10,6,2,456,452,1312,448,2048,444,8879,440,13,1920,1820,2320,1792,823,2176,1304,1336,2304,832,1736,584,1168,65,25,1552,703,708,1084,715,8767,952,2196],[]),
(0x7881e03d009b021e10b8023c43c27be02f000000000,[0x10470045e554dc0,0x224ad3a18690160,0x21960934e9430a0,0x921932152b31da0,0xa064008f32bcc0,0x2218d3996548240,0x70c30102277cd40,0x2196c41da590120,0x224ab33113934e0,0x185e65080e9c600],[12871,12867,10,6,2,424,715,1280,708,832,1176,1428,2220,820,2084,688,13,1952,1820,1212,1168,1684,1604,1192,1068,29,1576,1732,952,711,17,1332,25163],[])]

set_option maxRecDepth 9999 in
private def da_20_0 : Ds := [
(0x20f80401e0010f01ff03fe0ff87fc3fc7f9feff000000000,[0x188b224d0709800,0x5256e64a346a200,0x4a238c9434d00,0xcd05110e605060],[335,12875,1072,62,58,54,2124,1068,38,1060,42,46,24783,1568,2,204,460],[]),
(0x20f381c01e01ff01ff03e00f807c063cc7b1f8f000000000,[0x11a6409403450e0,0x6412f52da48c9c0,0x62a545a4d12c080,0x8065124ed33880,0x8c942ccc011d00,0x100653a0d325020],[591,66,58,54,8895,46,42,38,804,22,18,1552,436,10,6,2,30,61,49,2252,13,33],[]),
(0x20f07bc1e001ff010f021e087843c7c0f83e1f0000000000,[0x525835904e0b400,0x1c80b0d12262140,0x414e3310540cc00,0x741eb6d22661540,0x6be0b8b93351180,0x31c1424c6d438a0],[719,62,58,54,8899,26,22,18,948,46,42,38,420,10,6,2,1588,1536,49,2084,2064,25163,29,2464,1100,2248,715],[]),
(0x307201020f013800c701f00ff87fc7fcdfb7fbf000000000,[0x21a6828c5209c00,0x11a74180a809c80,0x5256f9460675180,0x10c2724cc545000,0x388911ccc809400,0x5ce2e540c963da0],[335,12875,812,54,50,1868,808,804,964,18,14,42,38,6,2,1432,972],[]),
(0x307801007900f0010f03860ff87fc7fc7f9feff000000000,[0x398a8248530c000,0xca209cc825260,0x5a92f94614721a0,0x94c2202879a060,0xc913a26609440,0x254c6850e02e21],[335,12875,1068,54,50,1868,1064,1060,452,10,26,42,38,18,2,2304,1440,204],[]),
(0x3072010171013800c7028e0ff87fc7fcdfb7fbf000000000,[0x408921ccc709400,0x28c530911439800,0x5256f9460675180,0x3a0830ccc2050a0,0x388911ccc809400],[335,12875,812,54,50,1868,808,804,964,18,14,42,38,6,2,1432,2060,332,836],[]),
(0x307801001f00f0010f03e00ff87fc7fc7f9feff000000000,[0x742296357353e40,0x5aa4f4c614721a0,0x204e5180d345040,0x399012cc821d000,0x6b98b8466a7c920],[335,12875,2248,1068,54,50,1868,38,1060,42,24783,1440,26],[]),
(0x30707861e0c17001ff011e047843c43cf83e1f0000000000,[0x5a5a08498e53e20,0x5a9926a5d1851e0,0x299846a1e775260,0x8c4b049288d140,0x21d232984d0b000,0x10cd12c8e805020,0x2350f2b29331dc0],[16971,58,8895,50,944,1692,42,38,22,18,824,10,6,2,420,1464,1680,53,1700,1936,2224,45,1956,1952,1096,964],[]),
(0xa03c1817181380087008e08387fc7fcffbffff000000000,[0x4c814cb11c8e0,0x1902e140e0320a0,0x104b1248f432000,0x290500b90735060,0x62e2a6c26e95120,0x4aa2f94da058580,0x53e13725a458d80,0x531308d1d26cd60,0x4cdd27c5676a980,0x5cdd2629346be20,0x380430a0d424ca0,0x199e0720f4240a0,0x531709b9346c5e0],[12879,12875,50,46,42,38,18,14,6,2,1096,2080,2232,1820,1084,707,2368,964,1100,2464,1996,332],[])]

set_option maxRecDepth 9999 in
private def da_20_1 : Ds := [
(0x30707a01e07170010f03fe047823c23cf83e1f0000000000,[0x2a2009b0ed33880,0x5a9916ca144b9e0,0x215a76410e35260,0x18046384b125100,0x218ac441c069e60,0x312812a04d3b060,0x2995322203701a0],[12875,54,50,8891,42,38,22,18,816,832,2064,10,6,2,420,1456,57,1828,1808,964,2204,13,1096],[]),
(0x503c3017161380047020e063821c7fcffbffff000000000,[0x4c814cb11c8e0,0x4cdb18498e5a140,0x104b1248f432000,0x194d001da120900,0x122269965409c00,0x314871a0540b400,0x62d4e8c24f4d260,0x1bd09291c681da0,0x41ca219030050c0,0x62e744b62e54240,0x63a4f5c1536d120,0x5317094db44c5c0],[12879,12875,46,42,38,18,14,6,2,696,1864,960,719,1096,21,1804,1948,1688,1824,61,2236,2328,1080,820,1988],[]),
(0x9013a810f8047190003700bc07603fc7fbffff000000000,[0x390c1820432cc00,0x100743949041820,0x41073148310401,0x30ca2051040c0e0,0x64a2f5cda855120,0x20c110c8e6440a0,0x194310220638880],[323,12879,1072,38,1344,1068,840,964,14,6,2,1920],[]),
(0x9031a81278053190003580b606703fc7fbffff000000000,[0x4a9905b671749e0,0xa21429c8618800,0x5c98f8cdb44a140,0x8186f1349209400,0x280501928831c20,0x1c1061149109c00,0x38a88180b030480,0x9a50e9298288d60],[323,12879,1072,38,1344,1068,840,964,10,2,46,2460,1568,1920,448],[]),
(0x903c2810f8047190003700bc061c3fc7fbffff000000000,[0x815e430c520b400,0x1448804d439060,0x10cd4394800c100,0x5c5e87492c9b540,0x8b16d9c9d44a140,0x2220628c5109c00],[323,12879,2380,1072,38,1344,1068,964,18,14,6,2,2432,2316],[]),
(0x906c2817180781900030e0a3849c3fc7fbffff000000000,[0x8126628c4f0b800,0x21406088e81d200,0x8880398b045060,0x64a2f5cda855120,0x8124530c4f0b400,0x8122538c4e0b400],[323,12879,1072,38,1344,1068,840,964,14,6,2,2432,1568,46,320],[]),
(0x901e28067800f190003e00e6070c3fc7fbffff000000000,[0x398b024c510a000,0x30c94004e22a200,0x41073148310401,0x5c98f8cdb44a140,0x1c10511c9209800,0x286143200438860,0x2c10321c5109800],[323,12879,1072,38,1344,1068,968,26,964,18,10,2,2456,1920,1928],[]),
(0x9007a80d98053190003580c987c03fc7fbffff000000000,[0x2c10321c5309800,0x3808508c4835200,0x5cd8f8c9c855120,0x88c71c10505080,0x1c10611c9109400,0x390d02c8530a000,0x4ae5099de854580],[323,12879,1072,38,1344,1068,968,708,10,2,46,2460,1568,960],[]),
(0x902aa8067800f190003e00e606a83fc7fbffff000000000,[0x1c10609c9311400,0x1c10511c9209800,0x5c58d9c9d452120,0x2c10321c5109800,0x1448804d439060,0x312051a05409c00,0x3508110ca782000,0x4b16e9414879da0],[323,12879,1072,38,1344,1068,968,836,46,1568,960],[]),
(0x9061a8067800f190003e00e604f03fc7fbffff000000000,[0x1c107110d309400,0x38054440a419820,0x5c5e87492c9b540,0x5c98f8cdb44a140,0x8ca71101432200,0x1c1051189209c00,0x2c1032185109c00],[323,12879,1072,38,1344,1068,968,26,964,18,10,2,2448,1920,1792,1928],[]),
(0x902e2806780f01900021e0e6068c3fc7fbffff000000000,[0x394c824c500bc00,0x18614220e601440,0x9ad8e945f452120,0x2060828ce605040,0x1c1051189209c00,0x10ce1344a884800,0x4c5e87496d62a60],[323,12879,1072,38,1344,1068,968,452,10,2,46,2460,1568],[])]

set_option maxRecDepth 9999 in
private def da_20_2 : Ds := [
(0x9051a80d98053190003580c985703fc7fbffff000000000,[0x18905240f301820,0x22214388c518020,0x9ad8e945f452120,0x390721410609400,0x29e020a28619000,0x81467134910b800,0x3c10209065050c0,0x536708bd2b74980],[323,12879,1072,38,1344,1068,968,708,10,2,46,2440,1568],[]),
(0x88838610f604780b8028e0dc04e01e0ffbffff000000000,[0x30668008ad1b8e0,0x7364c9c1e959940,0x1048c2c0f401900,0x248e928de889a60,0x394c120c5305100,0x4c9b47460f54d60,0xb0c9101c881da0,0x5a9f4745b24cd80,0x73681830cb02840,0x9c6837c8eb228a0],[12879,12875,42,38,18,14,6,2,312,700,1932,2120,948,719,1948,29,944,972,21,1792,1816,9,1472,956,49],[]),
(0x383078836080f01970021e02787fc23c47be1f0000000000,[0x22cec2a1e071a60,0x291023502b1cce0,0x4c5f46a9905ba40,0x1402a182478d120,0x9acee330b4221e0,0x2ace67310f25260,0x6ae117b15393920,0x23d1459d8e34ca0,0x52e0c4c5f46ba40],[12875,12871,46,38,18,684,8883,10,6,2,420,700,1936,696,1808,1324,1280,49,1552,1572,960,1608,1948,2224,13,1092,2108,2328,1956,1828,25167,952],[]),
(0x4131910669093a053820007f86b05b0e63ff9c000000000,[0x19cb30bd0011880,0x114947a0c009c60,0x1bd051189209c00,0x10b431c221a1e0,0x44a66844ee1d040,0x7946b1249109800,0x1bd061149009c00,0x3e8c2b56609120],[319,12879,444,10,1824,456,452,2440,448,2,2312,1080,1340],[]),
(0x4151910c69093a053820007f86b05b0ce3ff5c000000000,[0x121f0348b3190e0,0x2a1f400c2611c80,0x208b2321e0184e0,0x3002879c43250a0,0x7986d12c9109400,0x9c9686c28a73220,0x4122199c541c8c0,0x745945496d82660,0x816449da57d180],[319,12879,444,10,1824,456,452,2440,448,2,2312,5,2320,2228,719,2476,1080,1340],[]),
(0x415c110f09087a047820007f86e05e0c3bff47000000000,[0x52e4f726706c580,0x111e02a0d4184e0,0x741a84ce4c52e20,0x104ad24de835000,0x745945496d82660,0x195e702284088c0,0x741a99c59454960],[319,12879,2496,1080,1340,968,2372,18,14,708,6,2,2248,2304,2060,1536,37,1424,1096],[]),
(0x414e11146906ca053820007f86b064cae3ff63000000000,[0x3146814c8f0b000,0x79860134f223020,0x1a1f42904709800,0x745884cd4b93600,0x38c14218a20bd00,0x7497454d2d8b200,0x1ccb144a40a1e0,0x7946712c900b000,0x8cd0aa360070640,0x29881100f41bd00],[319,12879,1080,1340,10,456,448,432,2,2432,2312],[]),
(0x4134910aa9033a00f820007f87c0730d53ff96000000000,[0x791a5130730ac00,0x795a41b0520a400,0x1bd0511c9109800,0x40a441ccb43c420,0x38c26200b443c40,0x3143421c0343c40,0x28cc7090147a040,0x7458d84d3255160,0x2bd0321c5009800,0x7360f8b1535c920],[319,12879,956,1824,2460,712,836,576,2316,2184,719,2188],[]),
(0x4191911469113a09380180f985b03b0ae3fedc000000000,[0x54d316360f92dc0,0x410261bc403d0a0,0x188853c033450c0,0x8444a1a67471640,0x3991400de1208a0,0x5322f741b24cd60,0x4002431c7413ca0,0x72e5452670645a0,0x10ce13511324400,0x5360f745924cd60,0xbe8c2b52459c00,0x849625526973220],[447,12879,10,440,2,180,176,172,1800,164,1664,2448,2460,1220,828,1184,2068,1536,719,1680,1568,2196,2456,2328,1340,1612,2092],[])]

set_option maxRecDepth 9999 in
private def da_20_3 : Ds := [
(0x41d2112a890cca03c80060fe070c4cc55bfe5b000000000,[0x5322f726725c1a0,0x2982713c0345080,0x9440a0a66575200,0x30c2f030b43cc40,0x745804ce4b53600,0x2a05419c81780c0,0x9c40a0ae54811c0,0x8e27249132d000,0x10de0404c43d0a0,0x310341bc07120a0,0x74960552098b260],[447,12879,2,184,968,1092,832,1792,588,2456,37,2444,1560,2196,1416,1548,1432,304,1172,1340,712,2192,2324,1060,708,1544,719,1424,200,580],[]),
(0x41cc112b090b8a078800e0fc061c51c53bfe67000000000,[0x5360f74d3264560,0x189e0384c42d100,0xccee1465401a00,0x30cf4409e028480,0x20d947a1a559d20,0x104a4301141cce0,0x41c602184f0d0a0,0x8c8d09b84d0a800,0x541b47267162e40,0x140ae3c4080d240,0x9c42a1361471a40,0x191864a1a77d160],[575,12879,14,2,6,564,560,556,312,548,1676,1792,1548,2076,1420,2332,1164,2456,944,1684,2200,844,2452,1440,2440,1600,1220,1204,1740,2312],[]),
(0x3c107813a011b020f082e0047843c13c17bfff0000000000,[0x4c1a05c9ee8b140,0x189e8896120d000,0x10cf02450605020,0x5496e7c5904d1a0,0x230d46a0ee2ae60,0x10647499f41c400,0x545925b6137b920,0x9b50a21567619c0,0x21dc09b0cb2b500,0x4c96e7c1a154580,0x532305ca8f4b5c0,0x5361473d2c5ca20],[12875,12871,10,6,2,420,1152,719,712,836,1432,1556,2352,824,2220,692,49,45,1568,1472,1948,1808,1596,1864,57,944,13,1552,37,1424,1828,1080,1860,25167],[])]

private def La_9 : List ℕ := mp da_9_0

private def La_10 : List ℕ := mp da_10_0

private def La_11 : List ℕ := mp da_11_0

private def La_12 : List ℕ := mp da_12_0

private def La_13 : List ℕ := mp da_13_0

private def La_14 : List ℕ := mp da_14_0 ++ (mp da_14_1)

private def La_15 : List ℕ := mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2))

private def La_16 : List ℕ := mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2 ++ (mp da_16_3 ++ (mp da_16_4 ++ (mp da_16_5)))))

private def La_17 : List ℕ := mp da_17_0 ++ (mp da_17_1 ++ (mp da_17_2 ++ (mp da_17_3 ++ (mp da_17_4 ++ (mp da_17_5 ++ (mp da_17_6 ++ (mp da_17_7 ++ (mp da_17_8 ++ (mp da_17_9 ++ (mp da_17_10))))))))))

private def La_18 : List ℕ := mp da_18_0 ++ (mp da_18_1 ++ (mp da_18_2 ++ (mp da_18_3 ++ (mp da_18_4 ++ (mp da_18_5 ++ (mp da_18_6 ++ (mp da_18_7 ++ (mp da_18_8 ++ (mp da_18_9 ++ (mp da_18_10 ++ (mp da_18_11 ++ (mp da_18_12 ++ (mp da_18_13 ++ (mp da_18_14 ++ (mp da_18_15 ++ (mp da_18_16 ++ (mp da_18_17)))))))))))))))))

private def La_19 : List ℕ := mp da_19_0 ++ (mp da_19_1 ++ (mp da_19_2 ++ (mp da_19_3 ++ (mp da_19_4 ++ (mp da_19_5 ++ (mp da_19_6 ++ (mp da_19_7 ++ (mp da_19_8 ++ (mp da_19_9 ++ (mp da_19_10 ++ (mp da_19_11 ++ (mp da_19_12 ++ (mp da_19_13 ++ (mp da_19_14 ++ (mp da_19_15 ++ (mp da_19_16 ++ (mp da_19_17 ++ (mp da_19_18 ++ (mp da_19_19 ++ (mp da_19_20 ++ (mp da_19_21 ++ (mp da_19_22 ++ (mp da_19_23 ++ (mp da_19_24))))))))))))))))))))))))

private def La_20 : List ℕ := mp da_20_0 ++ (mp da_20_1 ++ (mp da_20_2 ++ (mp da_20_3)))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private def La_21 : List ℕ := []

private theorem ca_9 : Cov 9 0 Fa 9 La_9 := cov_base _ _ _

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_9_0 : ∀ p ∈ mp da_9_0, St 9 32 Fa 9 La_10 p :=
  bat_ok (by decide) (by decide) da_9_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_9 : (mp da_9_0) = La_9 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_10 : Cov 9 0 Fa 10 La_10 :=
  step (by decide) (by decide) ca_9 (ea_9 ▸ ga_9_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_10_0 : ∀ p ∈ mp da_10_0, St 9 32 Fa 10 La_11 p :=
  bat_ok (by decide) (by decide) da_10_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_10 : (mp da_10_0) = La_10 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_11 : Cov 9 0 Fa 11 La_11 :=
  step (by decide) (by decide) ca_10 (ea_10 ▸ ga_10_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_11_0 : ∀ p ∈ mp da_11_0, St 9 32 Fa 11 La_12 p :=
  bat_ok (by decide) (by decide) da_11_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_11 : (mp da_11_0) = La_11 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_12 : Cov 9 0 Fa 12 La_12 :=
  step (by decide) (by decide) ca_11 (ea_11 ▸ ga_11_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_12_0 : ∀ p ∈ mp da_12_0, St 9 32 Fa 12 La_13 p :=
  bat_ok (by decide) (by decide) da_12_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_12 : (mp da_12_0) = La_12 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_13 : Cov 9 0 Fa 13 La_13 :=
  step (by decide) (by decide) ca_12 (ea_12 ▸ ga_12_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_13_0 : ∀ p ∈ mp da_13_0, St 9 32 Fa 13 La_14 p :=
  bat_ok (by decide) (by decide) da_13_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_13 : (mp da_13_0) = La_13 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_14 : Cov 9 0 Fa 14 La_14 :=
  step (by decide) (by decide) ca_13 (ea_13 ▸ ga_13_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_14_0 : ∀ p ∈ mp da_14_0 ++ (mp da_14_1), St 9 32 Fa 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_14 : (mp da_14_0 ++ (mp da_14_1)) = La_14 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_15 : Cov 9 0 Fa 15 La_15 :=
  step (by decide) (by decide) ca_14 (ea_14 ▸ ga_14_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_15_0 : ∀ p ∈ mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2)), St 9 32 Fa 15 La_16 p :=
  st_append (bat_ok (by decide) (by decide) da_15_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_1 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_15_2 (by decide +kernel)))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_15 : (mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2))) = La_15 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_16 : Cov 9 0 Fa 16 La_16 :=
  step (by decide) (by decide) ca_15 (ea_15 ▸ ga_15_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_16_0 : ∀ p ∈ mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2 ++ (mp da_16_3 ++ (mp da_16_4 ++ (mp da_16_5))))), St 9 32 Fa 16 La_17 p :=
  st_append (bat_ok (by decide) (by decide) da_16_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_4 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_16_5 (by decide +kernel))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_16 : (mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2 ++ (mp da_16_3 ++ (mp da_16_4 ++ (mp da_16_5)))))) = La_16 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_17 : Cov 9 0 Fa 17 La_17 :=
  step (by decide) (by decide) ca_16 (ea_16 ▸ ga_16_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_17_0 : ∀ p ∈ mp da_17_0 ++ (mp da_17_1 ++ (mp da_17_2 ++ (mp da_17_3 ++ (mp da_17_4 ++ (mp da_17_5 ++ (mp da_17_6 ++ (mp da_17_7))))))), St 9 32 Fa 17 La_18 p :=
  st_append (bat_ok (by decide) (by decide) da_17_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_17_7 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_17_1 : ∀ p ∈ mp da_17_8 ++ (mp da_17_9 ++ (mp da_17_10)), St 9 32 Fa 17 La_18 p :=
  st_append (bat_ok (by decide) (by decide) da_17_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_17_9 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_17_10 (by decide +kernel)))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_17 : (mp da_17_0 ++ (mp da_17_1 ++ (mp da_17_2 ++ (mp da_17_3 ++ (mp da_17_4 ++ (mp da_17_5 ++ (mp da_17_6 ++ (mp da_17_7)))))))) ++ ((mp da_17_8 ++ (mp da_17_9 ++ (mp da_17_10)))) = La_17 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_18 : Cov 9 0 Fa 18 La_18 :=
  step (by decide) (by decide) ca_17 (ea_17 ▸ (st_append ga_17_0 ga_17_1))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_18_0 : ∀ p ∈ mp da_18_0 ++ (mp da_18_1 ++ (mp da_18_2 ++ (mp da_18_3 ++ (mp da_18_4 ++ (mp da_18_5 ++ (mp da_18_6 ++ (mp da_18_7))))))), St 9 32 Fa 18 La_19 p :=
  st_append (bat_ok (by decide) (by decide) da_18_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_18_7 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_18_1 : ∀ p ∈ mp da_18_8 ++ (mp da_18_9 ++ (mp da_18_10 ++ (mp da_18_11 ++ (mp da_18_12 ++ (mp da_18_13 ++ (mp da_18_14 ++ (mp da_18_15))))))), St 9 32 Fa 18 La_19 p :=
  st_append (bat_ok (by decide) (by decide) da_18_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_9 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_10 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_11 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_12 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_13 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_18_14 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_18_15 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_18_2 : ∀ p ∈ mp da_18_16 ++ (mp da_18_17), St 9 32 Fa 18 La_19 p :=
  st_append (bat_ok (by decide) (by decide) da_18_16 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_18_17 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_18 : (mp da_18_0 ++ (mp da_18_1 ++ (mp da_18_2 ++ (mp da_18_3 ++ (mp da_18_4 ++ (mp da_18_5 ++ (mp da_18_6 ++ (mp da_18_7)))))))) ++ ((mp da_18_8 ++ (mp da_18_9 ++ (mp da_18_10 ++ (mp da_18_11 ++ (mp da_18_12 ++ (mp da_18_13 ++ (mp da_18_14 ++ (mp da_18_15)))))))) ++ ((mp da_18_16 ++ (mp da_18_17)))) = La_18 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_19 : Cov 9 0 Fa 19 La_19 :=
  step (by decide) (by decide) ca_18 (ea_18 ▸ (st_append ga_18_0 (st_append ga_18_1 ga_18_2)))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_19_0 : ∀ p ∈ mp da_19_0 ++ (mp da_19_1 ++ (mp da_19_2 ++ (mp da_19_3 ++ (mp da_19_4 ++ (mp da_19_5 ++ (mp da_19_6 ++ (mp da_19_7))))))), St 9 32 Fa 19 La_20 p :=
  st_append (bat_ok (by decide) (by decide) da_19_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_19_7 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_19_1 : ∀ p ∈ mp da_19_8 ++ (mp da_19_9 ++ (mp da_19_10 ++ (mp da_19_11 ++ (mp da_19_12 ++ (mp da_19_13 ++ (mp da_19_14 ++ (mp da_19_15))))))), St 9 32 Fa 19 La_20 p :=
  st_append (bat_ok (by decide) (by decide) da_19_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_9 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_10 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_11 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_12 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_13 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_14 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_19_15 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_19_2 : ∀ p ∈ mp da_19_16 ++ (mp da_19_17 ++ (mp da_19_18 ++ (mp da_19_19 ++ (mp da_19_20 ++ (mp da_19_21 ++ (mp da_19_22 ++ (mp da_19_23))))))), St 9 32 Fa 19 La_20 p :=
  st_append (bat_ok (by decide) (by decide) da_19_16 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_17 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_18 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_19 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_20 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_21 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_19_22 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_19_23 (by decide +kernel))))))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_19_3 : ∀ p ∈ mp da_19_24, St 9 32 Fa 19 La_20 p :=
  bat_ok (by decide) (by decide) da_19_24 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_19 : (mp da_19_0 ++ (mp da_19_1 ++ (mp da_19_2 ++ (mp da_19_3 ++ (mp da_19_4 ++ (mp da_19_5 ++ (mp da_19_6 ++ (mp da_19_7)))))))) ++ ((mp da_19_8 ++ (mp da_19_9 ++ (mp da_19_10 ++ (mp da_19_11 ++ (mp da_19_12 ++ (mp da_19_13 ++ (mp da_19_14 ++ (mp da_19_15)))))))) ++ ((mp da_19_16 ++ (mp da_19_17 ++ (mp da_19_18 ++ (mp da_19_19 ++ (mp da_19_20 ++ (mp da_19_21 ++ (mp da_19_22 ++ (mp da_19_23)))))))) ++ ((mp da_19_24)))) = La_19 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_20 : Cov 9 0 Fa 20 La_20 :=
  step (by decide) (by decide) ca_19 (ea_19 ▸ (st_append ga_19_0 (st_append ga_19_1 (st_append ga_19_2 ga_19_3))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_20_0 : ∀ p ∈ mp da_20_0 ++ (mp da_20_1 ++ (mp da_20_2 ++ (mp da_20_3))), St 9 32 Fa 20 La_21 p :=
  st_append (bat_ok (by decide) (by decide) da_20_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_20_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_20_2 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_20_3 (by decide +kernel))))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_20 : (mp da_20_0 ++ (mp da_20_1 ++ (mp da_20_2 ++ (mp da_20_3)))) = La_20 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_21 : Cov 9 0 Fa 21 La_21 :=
  step (by decide) (by decide) ca_20 (ea_20 ▸ ga_20_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem xa (C : SimpleGraph (Fin 21)) (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False)
    (av : ∀ c ∈ Fa, ¬ Fit c C) : ¬ Fit (9, 0) C :=
  elim (b := 8) (B := 0) (F := Fa) (D := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide) ca_21 (by decide +kernel) C ht av


private theorem goal (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (no : (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)))
    (prev : (∀ I : Finset (Fin 21), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 21)))) :
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21))) := by
  have ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False := fun x y z h1 h2 h3 =>
    hC {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  have code : ∀ i j : Fin 11, i < j → (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      edgeBit 0x100a095042ad i.val j.val = false := by decide +kernel
  have t0 : ¬ Fit (11, 0x100a095042ad) C := fun ⟨f, hf⟩ =>
    no ⟨f, fun i j lt h => hf i j lt.ne (code i j lt h)⟩
  have t1 : ¬ Fit (10, 0) C := fun ⟨f, hf⟩ => prev (Finset.univ.map f) (by simp) (by
    intro x hx y hy ne
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hf i j (fun h => ne (congrArg f h)) (by simp [edgeBit]))
  have t2 : ¬ Fit (9, 0) C := xa C ht (by
    intro c hc
    rw [Fa, List.mem_cons, List.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact t0
    · exact t1)
  intro I hI hi
  refine t2 ⟨(I.equivFinOfCardEq hI).symm.toEmbedding.trans (Function.Embedding.subtype _), fun i j ne _ => ?_⟩
  exact hi ((I.equivFinOfCardEq hI).symm i).2 ((I.equivFinOfCardEq hI).symm j).2
    (fun h => ne ((I.equivFinOfCardEq hI).symm.injective (Subtype.ext h)))

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1.H1 := goal

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1_H1.leaf
