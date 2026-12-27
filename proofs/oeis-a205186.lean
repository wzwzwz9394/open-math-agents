import OMAStatements.S_oeis_a205186
import Mathlib

open OMA.S_oeis_a205186 Finset PowerSeries
abbrev S := Bool → Fin 2
abbrev E (a c : S) := ∃ t, a t = c t
def F (e : Bool) (N : ℕ) (x : ℕ → S) (i j : ℕ) := if (i+j).bodd = e then if i ≤ j then x (j-i) true else x (i-j) false else if i+j ≤ N then x (i+j) true else x (2*N-(i+j)) false
abbrev Z (m : ℕ → ℕ → Fin 2) (i j : ℕ) := m i j = m (i+1) (j+1) ∧ m i (j+1) = m (i+1) j
abbrev Φ e N m := ∀ i < N+1, ∀ j < N+1, (Z m i j ↔ (i+j).bodd = e)
def Y (f e : Bool) m (x : ℕ → S) := (∀ t, x (m+2) t = x m !t) ∧ (m.bodd = e → ∀ t, x (m+1) t = x (m+1) !t) ∧ ∀ j < m+1, j.bodd ≠ e → E (x j) (x (j+2)) → f = false ∧ ∀ i < j, i.bodd = e → ¬E (x i) (x (i+2))
abbrev T e N x := (e = false → x 0 true = x 0 false) ∧ Y (e && x 1 true = x 1 false) e N x
abbrev C' N := Fin (N+2) → Fin (N+2) → Fin 2
abbrev B {N} (M : C' N) (i j : ℕ) := M (.ofNat _ i) (.ofNat _ j)
theorem P n e : n.bodd = e ↔ n % 2 = e.toNat := by
  rw [Nat.mod_two_of_bodd]
  cases e <;> cases n.bodd <;> simp
theorem q {e N x} (h : T e N x) : Φ e N (F e (N+1) x) := by
  intro i a j b
  obtain ⟨h, k, l, m⟩ := h
  have := e.toNat_le
  simp only [P, F, Z, ne_eq] at *
  have c : i+1+j = i+(j+1) := by omega
  have r : (i+1+(j+1))%2 = (i+j)%2 := by omega
  by_cases p : (i+j)%2 = e.toNat
  · have : ¬(i+(j+1))%2 = e.toNat := by omega
    simp only [c, r, p, this]
    simp
  · have : (i+(j+1))%2 = e.toNat := by omega
    simp only [c, r, p, this, if_true, if_false, iff_false]
    intro ⟨g, o⟩
    have m := m (if i+j ≤ N then i+j else 2*N-(i+j)) (by grind) (by grind) (by
      clear m h o
      split at g
      · grind
      · grind)
    clear g l k
    have t := m.2 (if i ≤ j then j-i-1 else i-j-1)
    grind
theorem D {e N m} (h : Φ e N m) (k) : ∀ i j, i+k ≤ N+1 → j+k ≤ N+1 → ((i+j).bodd = e → m i j = m (i+k) (j+k)) ∧ ((i+j+k).bodd ≠ e → m (i+k) j = m i (j+k)) := by
  induction k with
  | zero => simp
  | succ k o =>
    intro i j p q
    have := e.toNat_le
    simp only [Φ, P, ne_eq] at *
    refine ⟨fun g => ((o i j (by omega) (by omega)).1 g).trans ((h (i+k) (by omega) (j+k) (by omega)).2 (by omega)).1, fun g => ((h (i+k) (by omega) j (by omega)).2 (by omega)).2.symm.trans (((o i (j+1) (by omega) (by omega)).2 (by omega)).trans (by grind))⟩
theorem R {e N x} (h : Φ e N (F e (N+1) x)) (a : e = false → x 0 true = x 0 false) (b : N.bodd = e → ∀ t, x (N+1) t = x (N+1) !t) (c : ∀ t, x (N+2) t = x N !t) : T e N x := by
  refine ⟨a, c, b, fun k l p ⟨t, g⟩ => ?_⟩
  have := e.toNat_le
  simp only [P, Φ, Z, ne_eq] at *
  obtain ⟨s, o⟩ : ∃ s, s = if t then k else 2*N-k := ⟨_, rfl⟩
  have q : s%2 = k%2 ∧ k ≤ s ∧ s+k ≤ 2*N := by split at o <;> omega
  have u i j (_ : i+j = s) (_ : i ≤ N) (_ : j ≤ N) (v : (if i ≤ j+1 then x (j+1-i) true else x (i-(j+1)) false) = if i+1 ≤ j then x (j-(i+1)) true else x (i+1-j) false) : False := by
    refine p (.trans (by omega) ((h i (by omega) j (by omega)).1 ⟨?_, by simpa only [F, P, show (i+(j+1))%2 = e.toNat by omega, show (i+1+j)%2 = e.toNat by omega, if_true] using v⟩))
    clear h v a
    simp only [F, P]
    have := c t
    cases t
    · grind
    · grind
  clear h c b o g
  constructor
  · by_contra f
    apply u (s/2) (s/2) <;> clear u <;> grind
  · intro i v w ⟨t, y⟩
    obtain ⟨c, b, m, n⟩ : ∃ a b, a+b = s ∧ b = a+i+1 := ⟨(s-(i+1))/2, (s+(i+1))/2, by omega⟩
    cases t
    · apply u b c <;> clear u <;> grind
    · apply u c b <;> clear u <;> grind
theorem H {e N m} (h : Φ e N m) : ∃ x, T e N x ∧ ∀ i ≤ N+1, ∀ j ≤ N+1, m i j = F e (N+1) x i j := by
  obtain ⟨x, r⟩ : ∃ x : ℕ → S, ∀ k t, x k t = if k = N+2 then (if t then m (N+1) 1 else m 0 N) else if t then m 0 k else m (N+1) (N+1-k) := ⟨_, fun _ _ => rfl⟩
  have d := D h
  have s : ∀ i ≤ N+1, ∀ j ≤ N+1, m i j = F e (N+1) x i j := by
    intro i p j q
    have a := d i 0 (j-i)
    have b := d (N+1-i) i j
    have c := d i 0 j
    have f := d (N+1-i) i (i+j-(N+1))
    clear d h
    simp only [F, P, r, ne_eq] at *
    split <;> split
    · clear b c f
      rw [Nat.sub_add_cancel ‹_›] at a
      grind
    · clear a c f
      grind
    · clear a b f
      grind
    · clear a b c
      grind
  have f := d (N+1) 0 0 (by omega) (by omega)
  simp at f
  refine ⟨x, R ?_ ?_ ?_ ?_, s⟩
  · intro i p j q
    have := h i p j q
    simp only [Z] at *
    rwa [← s, ← s, ← s, ← s] <;> omega
  · intro g
    simp [r, f.1 g]
  · intro g t
    have := f.2 (by simp [g])
    cases t <;> simp [r, this]
  · simp [r]
theorem I {e N x} (h : T e N x) k (_ : k ≤ N+1) : F e (N+1) x 0 k = x k true ∧ F e (N+1) x (N+1) (N+1-k) = x k false := by
  have a := h.1
  have b g := h.2.2.1 g true
  clear h
  simp only [F, P] at *
  have := e.toNat_le
  grind
open Classical in
theorem U {e N} : #{M : C' N | Φ e N (B M)} = #{w : Fin (N+2) → S | ∃ x, T e N x ∧ ∀ j : Fin (N+2), x j = w j} := by
  have o (M : C' N) (h : M ∈ filter (Φ e N <| B ·) univ) := H (mem_filter.1 h).2
  refine card_bij (fun M h k => (o M h).choose k) (fun M h => by simpa using ⟨_, (o M h).choose_spec.1, fun _ => rfl⟩) (fun M h M' h' g => ?_) fun w h => ?_
  · ext a b
    have t k (l : k ≤ N+1) := congrFun g ⟨k, by omega⟩
    have u := (o M h).choose_spec.2 a a.is_le b b.is_le
    have v := (o M' h').choose_spec.2 a a.is_le b b.is_le
    simp [B, F] at u v
    rw [u, v]
    split_ifs <;> exact congr(($(t _ (by omega)) _).1)
  · obtain ⟨x, h, i⟩ := (mem_filter.1 h).2
    have y k (h : k ≤ N+1) : (Fin.ofNat (N+2) k).1 = k := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun i j => F e (N+1) x i j, mem_filter.2 ⟨mem_univ _, fun i a j b => ?_⟩, funext fun k => funext fun t => ?_⟩
    · simpa only [Z, B, y i (by omega), y j (by omega), y (i+1) (by omega), y (j+1) (by omega)] using q h i a j b
    · generalize_proofs p
      have ⟨a, b⟩ := p.choose_spec
      have := I a k k.is_le
      rw [← b _ (by omega) _ (by omega), ← b _ (by omega) _ (by omega), B, B, y _ (by omega), y _ (by omega), y _ (by omega), y _ (by omega)] at this
      have := I h k k.is_le
      cases t <;> grind
def G : ℕ → S → S → Bool → Bool → ℕ
  | 0, a, b, f, e => if if e then f ∧ a true = a false else b true ≠ b false then 0 else 1
  | m+1, a, b, f, e => ∑ c, if e ∧ f ∧ E a c then 0 else G m b c (f || !e && E a c) !e
def L (a b : S) (f e : Bool) m (w : Fin m → S) := ∃ x : ℕ → S, x 0 = a ∧ x 1 = b ∧ (∀ j : Fin m, x (j+2) = w j) ∧ Y f e m x
theorem l {a b f e m c w} : L a b f e (m+1) (Fin.cons c w) ↔ ¬(e ∧ f ∧ E a c) ∧ L b c (f || !e && E a c) (!e) m w := by
  constructor
  · intro ⟨x, h, i, j, k, l, o⟩
    simp [Fin.forall_fin_succ] at j
    simp only [Nat.forall_lt_succ_left, Nat.bodd_succ, Nat.bodd_zero, h, zero_add, j.1] at o
    refine ⟨by grind, fun j => x (j+1), i, j.1, j.2, k, ?_, ?_⟩
    · simpa [Bool.not_eq_eq_eq_not] using l
    · simp only [Nat.forall_lt_succ_left, Nat.bodd_succ, Nat.bodd_zero]
      grind
  · intro ⟨g, x, h, i, j, k, l, o⟩
    refine ⟨fun j => j.casesOn a x, rfl, h, by simp [Fin.forall_fin_succ, *], k, ?_, ?_⟩
    · simpa [Bool.not_eq_eq_eq_not] using l
    · simp only [Nat.forall_lt_succ_left, Nat.bodd_succ, Nat.bodd_zero, h, i, Nat.rec_zero] at o ⊢
      grind
theorem g (m) : ∀ a b f e, G (m+5) a b f e + 16 * G (m+1) a b f e = 8 * G (m+3) a b f e := by
  induction m with
  | zero => decide +kernel
  | succ m h =>
    intro a b f e
    rw [G, G, G, mul_sum, mul_sum, ← sum_add_distrib]
    congr with c
    split <;> simp [h]
open Classical in
theorem K (m) : ∀ a b f e, #{w | L a b f e m w} = G m a b f e := by
  induction m with
  | zero =>
    intro a b f e
    have : L a b f e 0 = fun _ => ¬ if e then f ∧ a true = a false else b true ≠ b false := by
      ext
      constructor
      · rintro ⟨x, rfl, rfl, _, k, l, o⟩
        have := o 0
        simp [k] at *
        grind
      · intro h
        refine ⟨fun | 0 => a | 1 => b | _ => (a !·), rfl, rfl, nofun, by simp, ?_, ?_⟩ <;> simp <;> grind
    simp only [this, G]
    split_ifs <;> simp [*]
  | succ m h =>
    intro a b f e
    rw [G, card_filter, ← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, l, ← h, card_filter, Equiv.coe_fn_mk]
    congr with c
    split <;> simp only [*] <;> simp
open Classical in
theorem A (N) : a (N+1) = ∑ e : Bool, ∑ b : S, ∑ c : S, if e = false ∧ b true ≠ b false then 0 else G N b c (e && c true = c false) e := by
  trans #{M : C' N | ∃ e, Φ e N (B M)}
  · rw [a, ← Set.ncard_coe_finset]
    congr
    ext M
    rw [mem_val, mem_filter_univ]
    unfold Φ
    change _ ∧ _ ↔ _
    have w (i j : ℕ) (_ : i < N+2) (_ : j < N+2) : v M i j = B M i j := by simp [B, v, *, Fin.ofNat, Nat.mod_eq_of_lt]
    generalize B M = m at *
    have a i j (_ : i < N+1) (_ : j+1 < N+1) : cw M i j ≠ cw M i (j+1) ↔ (Z m i j ↔ ¬Z m i (j+1)) := by
      rw [cw, cw, w, w, w, w, w, w] <;> try omega
      unfold Z
      generalize m i j = a, m i (j+1) = b, m i (j+1+1) = c, m (i+1) j = d, m (i+1) (j+1) = e, m (i+1) (j+1+1) = f
      decide +revert
    have b i j (_ : i+1 < N+1) (_ : j < N+1) : cw M i j ≠ cw M (i+1) j ↔ (Z m i j ↔ ¬Z m (i+1) j) := by
      rw [cw, cw, w, w, w, w, w, w] <;> try omega
      unfold Z
      generalize m i j = a, m i (j+1) = b, m (i+1+1) j = c, m (i+1) j = d, m (i+1) (j+1) = e, m (i+1+1) (j+1) = f
      decide +revert
    clear w
    generalize Z m = z at *
    constructor
    · intro ⟨f, g⟩
      use !decide (z 0 0)
      have r i : i < N+1 → (z 0 i ↔ (0+i).bodd = !decide (z 0 0)) := by
        induction i with
        | zero => simp
        | succ i o => grind [Nat.bodd_succ]
      intro i
      induction i with
      | zero => exact fun _ => r
      | succ i o =>
        intro k j l
        have := g i j k l
        rw [add_right_comm, Nat.bodd_succ]
        grind
    · intro ⟨e, g⟩
      constructor <;> intro i j p q
      · rw [a _ _ p q, g, g, ← add_assoc, Nat.bodd_succ] <;> first | omega | cases e <;> simp
      · rw [b _ _ p q, g, g, add_right_comm, Nat.bodd_succ] <;> first | omega | cases e <;> simp
  trans ∑ e : Bool, #{M : C' N | Φ e N (B M)}
  · rw [Fintype.sum_bool, ← card_union_of_disjoint]
    · congr
      ext
      simp [or_comm]
    · rw [disjoint_filter]
      intro M _ h i
      have := h 0
      have := i 0
      grind
  congr with e
  rw [U, card_filter, ← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  congr with b
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  congr with c
  split
  · exact sum_eq_zero fun y _ => if_neg fun ⟨x, h, k⟩ => by
      have := k 0
      simp [Fin.consEquiv] at this
      grind
  · rw [← K, card_filter]
    congr! with y
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, L]
    constructor
    · rintro ⟨x, ⟨h, k⟩, rfl, rfl, n⟩
      exact ⟨x, rfl, rfl, n, k⟩
    · rintro ⟨x, rfl, rfl, k, l⟩
      exact ⟨x, ⟨by grind, l⟩, rfl, rfl, k⟩
theorem OMA.solution : type_of% @OMA.S_oeis_a205186.main := by
  have h n : a (n+6) + 16 * a (n+2) = 8 * a (n+4) := by
    simp only [A, mul_sum, ← sum_add_distrib]
    congr! 3
    split <;> simp [g]
  have v : a 1 = 16 ∧ a 2 = 40 ∧ a 3 = 124 ∧ a 4 = 256 ∧ a 5 = 736 := by
    simp only [A]
    decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [v, coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> norm_num
    have := h n
    zify at this
    grind
  · rintro (_ | _ | _ | _ | _ | _ | n) <;> grind
