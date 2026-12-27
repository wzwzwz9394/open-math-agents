import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H1

noncomputable def poly (a : List ℤ) : Polynomial ℤ :=
  a.foldr (fun c p => C c + X * p) 0

abbrev State := ℕ × List ℤ

def digit (a : List ℤ) (r : List ℤ) (v : ℤ) : ℤ :=
  r.getD 0 0 + a.getD 0 0 * v

def shift (a : List ℤ) (r : List ℤ) (v : ℤ) : List ℤ :=
  (List.range a.length).map (fun i => r.getD (i + 1) 0 + a.getD (i + 1) 0 * v)

def allowed (phase : ℕ) (d : ℤ) : Prop :=
  if phase = 0 then d = 1 else d = 0 ∨ d = -1

def phaseAfter (phase : ℕ) (d : ℤ) : ℕ :=
  if phase = 2 ∨ d = -1 then 2 else 1

def step (a : List ℤ) (s : State) (v : ℤ) : State :=
  (phaseAfter s.1 (digit a s.2 v), shift a s.2 v)

def valid (a : List ℤ) (k : ℕ) (s : State) : Prop :=
  s.1 < 3 ∧ s.2.length = a.length ∧ ∀ u ∈ s.2, |u| ≤ (k : ℤ)

def edge (a : List ℤ) (b k : ℕ) (s t : State) : Prop :=
  ∃ v : ℤ, |v| ≤ (b : ℤ) ∧ allowed s.1 (digit a s.2 v) ∧
    t = step a s v ∧ valid a k t

def start (a : List ℤ) : State := (0, List.replicate a.length 0)

def finish (a : List ℤ) : State := (2, List.replicate a.length 0)

def phase (s : Finset ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if s.Nonempty then 2 else 1

noncomputable def digits (s : Finset ℕ) : Polynomial ℤ :=
  1 - ∑ i ∈ s, X ^ i

def small (a : List ℤ) (b : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
    ∃ q : Polynomial ℤ, digits s = poly a * q ∧ ∀ j, |q.coeff j| ≤ (b : ℤ)

theorem coeff_list (a : List ℤ) (i : ℕ) : (poly a).coeff i = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons x a ih =>
    change (C x + X * poly a).coeff i = _
    cases i with
    | zero => simp
    | succ i => rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

theorem shift_length (a r : List ℤ) (v : ℤ) : (shift a r v).length = a.length := by
  simp [shift]

theorem poly_replicate (n : ℕ) : poly (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, poly] at ih ⊢; grind

theorem shift_equation {a r : List ℤ} (hr : r.length = a.length) (v : ℤ) :
    poly r + C v * poly a = C (digit a r v) + X * poly (shift a r v) := by
  ext i
  cases i with
  | zero =>
    simp [coeff_list, digit, mul_comm]
  | succ i =>
    simp only [coeff_add, coeff_C_mul, coeff_C_succ, zero_add, coeff_X_mul, coeff_list]
    by_cases hi : i < a.length
    · simp [shift, List.getD_eq_getElem?_getD, hi, mul_comm]
    · rw [List.getD_eq_default _ _ (by omega : r.length ≤ i + 1),
        List.getD_eq_default _ _ (by omega : a.length ≤ i + 1),
        List.getD_eq_default _ _ (by simpa [shift_length] using Nat.le_of_not_gt hi)]
      simp

theorem coeff_step (q : Polynomial ℤ) (v : ℤ) (n i : ℕ) :
    (q + C v * X ^ n).coeff i = q.coeff i + if i = n then v else 0 := by
  simp [coeff_add, coeff_X_pow, mul_ite]

theorem insert_digit (s : Finset ℕ) {n : ℕ} (hn : n ∉ s) :
    (∑ i ∈ insert n s, (X : Polynomial ℤ) ^ i) = X ^ n + ∑ i ∈ s, X ^ i :=
  Finset.sum_insert hn

theorem start_valid (a : List ℤ) (k : ℕ) : valid a k (start a) := by
  simp [valid, start, List.mem_replicate]

theorem step_phase (s : Finset ℕ) (n : ℕ) (d : ℤ)
    (h : allowed (phase s n) d) (hzero : n = 0 → s = ∅) :
    phaseAfter (phase s n) d = phase (if d = -1 then insert n s else s) (n + 1) := by
  by_cases hn : n = 0
  · subst n
    have hd : d = 1 := by simpa [phase, allowed] using h
    simp [phase, phaseAfter, hd, hzero rfl]
  · by_cases hs : s.Nonempty <;> by_cases hd : d = -1 <;>
      simp [phase, phaseAfter, hn, hs, hd]

theorem path_sound {a : List ℤ} {b k : ℕ} {t : State}
    (h : Relation.ReflTransGen (edge a b k) (start a) t) :
    ∃ (n : ℕ) (s : Finset ℕ) (q : Polynomial ℤ),
      t.1 = phase s n ∧ (∀ i ∈ s, 0 < i ∧ i < n) ∧
      t.2.length = a.length ∧
      poly a * q = (if n = 0 then 0 else 1) - (∑ i ∈ s, X ^ i) + X ^ n * poly t.2 ∧
      (∀ i, |q.coeff i| ≤ (b : ℤ)) ∧ (∀ i, n ≤ i → q.coeff i = 0) := by
  induction h with
  | refl =>
    refine ⟨0, ∅, 0, ?_, by simp, by simp [start], ?_, by simp, by simp⟩
    · rfl
    · simp [start, poly_replicate]
  | @tail r t _ he ih =>
    obtain ⟨n, s, q, hphase, hs, hlen, hq, hbound, hzero⟩ := ih
    obtain ⟨v, hv, hallow, rfl, _⟩ := he
    let d := digit a r.2 v
    let sn := if d = -1 then insert n s else s
    have hd : allowed (phase s n) d := by simpa [d, hphase] using hallow
    have hs0 (hn : n = 0) : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (hs i hi).2
      omega
    have hsnew (i : ℕ) (hi : i ∈ sn) : 0 < i ∧ i < n + 1 := by
      by_cases heq : d = -1
      · have hn : n ≠ 0 := by
          intro h0
          simp [allowed, phase, h0, heq] at hd
        simp only [sn, if_pos heq, Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · omega
        · have := hs i hi
          omega
      · have := hs i (by simpa [sn, heq] using hi)
        omega
    have hdiff :
        (if n = 0 then (0 : Polynomial ℤ) else 1) - (∑ i ∈ s, X ^ i) + C d * X ^ n =
          1 - (∑ i ∈ sn, X ^ i) := by
      by_cases hn : n = 0
      · have hd1 : d = 1 := by by_cases he : s.Nonempty <;> simpa [allowed, phase, hn, he] using hd
        simp [hn, hd1, sn, hs0 hn]
      · rcases (show d = 0 ∨ d = -1 by by_cases he : s.Nonempty <;> simpa [allowed, phase, hn, he] using hd) with hd0 | hdn
        · simp [hd0, hn, sn]
        · have hnot : n ∉ s := fun hmem => (lt_irrefl n) (hs n hmem).2
          rw [show sn = insert n s by simp [sn, hdn], insert_digit _ hnot]
          simp [hn, hdn]
          ring
    refine ⟨n + 1, sn, q + C v * X ^ n, ?_, hsnew, shift_length _ _ _, ?_, ?_, ?_⟩
    · change phaseAfter r.1 d = phase sn (n + 1)
      rw [hphase]
      exact step_phase s n d hd hs0
    · change poly a * (q + C v * X ^ n) =
        (if n + 1 = 0 then 0 else 1) - (∑ i ∈ sn, X ^ i) + X ^ (n + 1) * poly (shift a r.2 v)
      rw [if_neg (by omega)]
      calc
        _ = ((if n = 0 then (0 : Polynomial ℤ) else 1) - ∑ i ∈ s, X ^ i) +
            X ^ n * (poly r.2 + C v * poly a) := by rw [mul_add, hq]; ring
        _ = _ := by
          rw [shift_equation hlen v, ← hdiff, pow_succ]
          ring
    · intro i
      rw [coeff_step]
      by_cases hi : i = n
      · subst i
        simpa [hzero n le_rfl] using hv
      · simpa [hi] using hbound i
    · intro i hi
      rw [coeff_step, if_neg (by omega), hzero i (by omega), add_zero]


noncomputable def drop (p : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => p
  | n + 1 => (drop p n).divX

theorem coeff_drop (p : Polynomial ℤ) (n i : ℕ) :
    (drop p n).coeff i = p.coeff (n + i) := by
  induction n generalizing i with
  | zero => simp [drop]
  | succ n ih => simp [drop, coeff_divX, ih, Nat.add_assoc, Nat.add_comm 1]

def mass (a : List ℤ) : ℕ := (a.map Int.natAbs).sum

theorem mass_eq (a : List ℤ) :
    (mass a : ℤ) = ∑ i ∈ Finset.range a.length, |a.getD i 0| := by
  induction a with
  | nil => simp [mass]
  | cons x a ih =>
    simp only [mass, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_natAbs,
      List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih, add_comm]
    rfl

theorem poly_range (a : List ℤ) :
    poly a = ∑ i ∈ Finset.range a.length, C (a.getD i 0) * X ^ i := by
  ext j
  rw [coeff_list, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range a.length
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    by_cases he : j = i
    · subst j
      exact (hj hi).elim
    · simp [he]

theorem product_bound (a : List ℤ) (q : Polynomial ℤ) {b : ℕ}
    (hq : ∀ i, |q.coeff i| ≤ (b : ℤ)) (j : ℕ) :
    |(poly a * q).coeff j| ≤ ((b * mass a : ℕ) : ℤ) := by
  rw [poly_range, Finset.sum_mul, finsetSum_coeff, Int.natCast_mul, mass_eq, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul, mul_comm (b : ℤ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split
  · exact hq _
  · simp

theorem coeff_digits (s : Finset ℕ) (hz : 0 ∉ s) (n : ℕ) :
    (digits s).coeff n = if n = 0 then 1 else if n ∈ s then -1 else 0 := by
  simp only [digits, coeff_sub, coeff_one, finsetSum_coeff, coeff_X_pow]
  have hsum : (∑ i ∈ s, if n = i then (1 : ℤ) else 0) = if n ∈ s then 1 else 0 := by simp
  rw [hsum]
  by_cases hn : n = 0
  · subst n
    simp [hz]
  · by_cases hm : n ∈ s <;> simp [hn, hm]

theorem path_complete {a : List ℤ} {b k : ℕ} (hk : 1 + b * mass a ≤ k)
    (h : small a b) : Relation.ReflTransGen (edge a b k) (start a) (finish a) := by
  obtain ⟨s, hs, hz, q, hq, hbound⟩ := h
  let r : ℕ → List ℤ := Nat.rec (List.replicate a.length 0)
    (fun n r => shift a r ((drop q n).coeff 0))
  let f (n : ℕ) : State := (phase (s.filter (· < n)) n, r n)
  have hlen (n : ℕ) : (r n).length = a.length := by
    cases n
    · simp [r]
    · exact shift_length _ _ _
  have hp (n : ℕ) : poly (r n) = drop (digits s) n - poly a * drop q n := by
    induction n with
    | zero => simp [r, poly_replicate, drop, hq]
    | succ n ih =>
      have he := shift_equation (hlen n) ((drop q n).coeff 0)
      have hrec : r (n + 1) = shift a (r n) ((drop q n).coeff 0) := rfl
      have ha := X_mul_divX_add (drop q n)
      have hd := X_mul_divX_add (drop (digits s) n)
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) he
      simp only [coeff_add, coeff_C_mul, coeff_C_zero, coeff_X_mul_zero, add_zero] at hc
      rw [ih, coeff_sub, mul_coeff_zero] at hc
      have heq : digit a (r n) ((drop q n).coeff 0) = (drop (digits s) n).coeff 0 := by
        linarith only [hc]
      apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
      rw [hrec, drop, drop]
      rw [heq, ih] at he
      linear_combination -he - hd + poly a * ha
  have hdigit (n : ℕ) : digit a (r n) ((drop q n).coeff 0) = (digits s).coeff n := by
    have hindex := coeff_drop (digits s) n 0
    rw [Nat.add_zero] at hindex
    rw [← hindex]
    have he := shift_equation (hlen n) ((drop q n).coeff 0)
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) he
    simp only [coeff_add, coeff_C_mul, coeff_C_zero, coeff_X_mul_zero, add_zero] at hc
    rw [hp, coeff_sub, mul_coeff_zero] at hc
    linarith only [hc]
  have hfvalid (n : ℕ) : valid a k (f n) := by
    refine ⟨?_, hlen n, ?_⟩
    · dsimp [f, phase]
      split_ifs <;> omega
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hcoeff : (poly (r n)).coeff i = (r n)[i] := by
        rw [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
      have hd : |(drop (digits s) n).coeff i| ≤ 1 := by
        rw [coeff_drop, coeff_digits _ hz]
        split
        · norm_num
        · split <;> norm_num
      have hm := product_bound a (drop q n) (fun j => by rw [coeff_drop]; exact hbound _) i
      rw [← hcoeff, hp, coeff_sub]
      exact (by
        have ht := abs_add_le ((drop (digits s) n).coeff i) (-(poly a * drop q n).coeff i)
        rw [← sub_eq_add_neg, abs_neg] at ht
        exact ht.trans ((add_le_add hd hm).trans (by exact_mod_cast hk)))
  have hfzero : f 0 = start a := rfl
  have hnext (n : ℕ) : edge a b k (f n) (f (n + 1)) := by
    refine ⟨(drop q n).coeff 0, by rw [coeff_drop]; exact hbound _, ?_, ?_, hfvalid _⟩
    · change allowed (phase (s.filter (· < n)) n) (digit a (r n) _)
      rw [hdigit, coeff_digits _ hz]
      by_cases hn : n = 0
      · simp [phase, allowed, hn]
      · by_cases hm : n ∈ s <;> by_cases he : (s.filter (· < n)).Nonempty <;> simp [phase, allowed, hn, hm, he]
    · have hfilter : s.filter (· < n + 1) =
          if n ∈ s then insert n (s.filter (· < n)) else s.filter (· < n) := by
        ext j
        by_cases he : j = n
        · subst j
          by_cases hm : n ∈ s <;> simp [hm]
        · have hlt : j ≤ n ↔ j < n := by omega
          by_cases hm : n ∈ s <;> simp [Finset.mem_filter, hm, he, hlt]
      change (phase (s.filter (· < n + 1)) (n + 1), r (n + 1)) =
        (phaseAfter (phase (s.filter (· < n)) n) (digit a (r n) _),
          shift a (r n) ((drop q n).coeff 0))
      congr 1
      rw [hdigit, coeff_digits _ hz, hfilter]
      by_cases hn : n = 0
      · subst n
        simp [phase, phaseAfter, hz]
      · by_cases hm : n ∈ s <;> by_cases he : (s.filter (· < n)).Nonempty <;>
          simp [phase, phaseAfter, hn, hm, he]
  have hreach (n : ℕ) : Relation.ReflTransGen (edge a b k) (start a) (f n) := by
    induction n with
    | zero => rw [hfzero]
    | succ n ih => exact ih.tail (hnext n)
  let N := q.natDegree + (digits s).natDegree + s.max' hs + 1
  have hn : 0 < N := by dsimp [N]; omega
  have hfilter : s.filter (· < N) = s := by
    apply Finset.filter_true_of_mem
    intro j hj
    have := Finset.le_max' s j hj
    dsimp [N]
    omega
  have hd0 : drop (digits s) N = 0 := by
    ext i
    rw [coeff_drop, coeff_zero]
    apply coeff_eq_zero_of_natDegree_lt
    dsimp [N]
    omega
  have hq0 : drop q N = 0 := by
    ext i
    rw [coeff_drop, coeff_zero]
    apply coeff_eq_zero_of_natDegree_lt
    dsimp [N]
    omega
  have hr0 : poly (r N) = 0 := by rw [hp N, hq0, hd0]; simp
  have hlist : r N = List.replicate a.length 0 := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hj
    have he := congrArg (fun p : Polynomial ℤ => p.coeff i) hr0
    simpa [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using he
  have hend : f N = finish a := by
    simp [f, finish, phase, hn.ne', hfilter, hs, hlist]
  simpa only [hend] using hreach N

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H1
namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H1

def choices (b : ℕ) : List ℤ :=
  (List.range (2 * b + 1)).map (fun i : ℕ => (i : ℤ) - (b : ℤ))

theorem mem_choices (b : ℕ) (v : ℤ) :
    v ∈ choices b ↔ |v| ≤ (b : ℤ) := by
  rw [choices, List.mem_map, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    omega
  · intro hv
    refine ⟨(v + (b : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩

def closed (a : List ℤ) (b k : ℕ) (l : List State) : Prop :=
  start a ∈ l ∧ finish a ∉ l ∧
    ∀ t ∈ l, ∀ v ∈ choices b,
      allowed t.1 (digit a t.2 v) → valid a k (step a t v) → step a t v ∈ l

theorem finite_valid (a : List ℤ) (k : ℕ) : Set.Finite {s : State | valid a k s} := by
  let listed (u : Fin 3 × (Fin a.length → Fin (2*k+1))) : State :=
    (u.1.val, List.ofFn fun i => ((u.2 i).val : ℤ) - (k : ℤ))
  apply (Set.finite_range listed).subset
  rintro ⟨j, l⟩ ⟨hj, hl, hb⟩
  let digitAt (i : Fin a.length) : ℤ := l[i.val]'(by rw [hl]; exact i.isLt)
  have hmem (i : Fin a.length) : digitAt i ∈ l := List.getElem_mem _
  have ha (i : Fin a.length) := abs_le.mp (hb _ (hmem i))
  let packed (i : Fin a.length) : Fin (2*k+1) :=
    ⟨(digitAt i + (k : ℤ)).toNat, by have := ha i; omega⟩
  refine ⟨(⟨j, hj⟩, packed), ?_⟩
  change (j, (List.ofFn (fun i => ((packed i).val : ℤ) - (k : ℤ)))) = (j, l)
  congr 1
  change (List.ofFn (fun i => ((packed i).val : ℤ) - (k : ℤ))) = l
  apply List.ext_getElem (by simp [hl])
  intro i hi hil
  rw [List.getElem_ofFn]
  have harg : i < a.length := by simpa only [List.length_ofFn] using hi
  have hh := ha ⟨i, harg⟩
  change (↑((l[i] + (k : ℤ)).toNat) : ℤ) - (k : ℤ) = l[i]
  change -(k : ℤ) ≤ l[i] ∧ l[i] ≤ (k : ℤ) at hh
  omega

theorem closed_iff (a : List ℤ) (b k : ℕ) :
    (∃ l, closed a b k l) ↔ ¬ Relation.ReflTransGen (edge a b k) (start a) (finish a) := by
  constructor
  · rintro ⟨l, hs, hf, hc⟩ hr
    have inc (t : State) (h : Relation.ReflTransGen (edge a b k) (start a) t) : t ∈ l := by
      induction h with
      | refl => exact hs
      | @tail r t _ he ih =>
        obtain ⟨v, hv, hd, rfl, ht⟩ := he
        exact hc r ih v ((mem_choices _ _).2 hv) hd ht
    exact hf (inc _ hr)
  · intro hn
    classical
    let rs : Set State := { s | Relation.ReflTransGen (edge a b k) (start a) s }
    have hin : rs ⊆ {s | valid a k s} := by
      intro r hr
      change Relation.ReflTransGen (edge a b k) (start a) r at hr
      cases hr with
      | refl => exact start_valid _ _
      | tail _ he => exact he.choose_spec.2.2.2
    let f := ((finite_valid a k).subset hin).toFinset
    have hf (s : State) : s ∈ f.toList ↔
        Relation.ReflTransGen (edge a b k) (start a) s := by simp [f, rs]
    refine ⟨f.toList, (hf _).2 Relation.ReflTransGen.refl, fun h => hn ((hf _).1 h), ?_⟩
    intro r hl v hv hd ht
    exact (hf _).2 (((hf _).1 hl).tail ⟨v, (mem_choices _ _).1 hv, hd, rfl, ht⟩)

theorem graph_iff {a : List ℤ} {b k : ℕ} (hk : 1 + b * mass a ≤ k) :
    (∃ l, closed a b k l) ↔ ¬ small a b := by
  rw [closed_iff]
  constructor
  · exact fun h hb => h (path_complete hk hb)
  · intro h hb
    obtain ⟨n, s, q, hphase, hs, _, hq, hbound, _⟩ := path_sound hb
    change 2 = phase s n at hphase
    have hn : n ≠ 0 := by intro he; simp [phase, he] at hphase
    have hne : s.Nonempty := by by_contra hh; simp [phase, hn, hh] at hphase
    have hz : 0 ∉ s := fun hmem => (Nat.lt_irrefl 0) (hs 0 hmem).1
    exact h ⟨s, hne, hz, q, by simpa [hn, finish, poly_replicate, digits] using hq.symm, hbound⟩

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H1
open Encodable Primrec

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H1

theorem encode_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

theorem encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

theorem pnatAbs : Primrec Int.natAbs := by
  refine ((nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2))).of_eq ?_
  intro i
  cases i with
  | ofNat n =>
    change (encode (Int.ofNat n) + 1) / 2 = n
    rw [encode_ofNat]
    omega
  | negSucc n =>
    change (encode (Int.negSucc n) + 1) / 2 = n + 1
    rw [encode_negSucc]
    omega

theorem pcast : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact (nat_mul.comp (Primrec.const 2) Primrec.id).of_eq (fun n => (encode_ofNat n).symm)

theorem ppred_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_ofNat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_negSucc]; omega

theorem plist_sum {α : Type} [Primcodable α] [Add α] [Zero α]
    (h : Primrec₂ ((· + ·) : α → α → α)) : Primrec (List.sum : List α → α) := by
  rw [show (List.sum : List α → α) = fun l => l.foldr (· + ·) 0 from rfl]
  exact list_foldr Primrec.id (Primrec.const 0) (h.comp (fst.comp snd) (snd.comp snd)).to₂

theorem pmass : Primrec mass :=
  (plist_sum nat_add).comp (list_map Primrec.id (pnatAbs.comp snd).to₂)

theorem pmem {α : Type} [Primcodable α] : PrimrecRel (fun (x : α) (l : List α) => x ∈ l) :=
  ((Primrec.eq : PrimrecRel (@Eq α)).exists_mem_list.swap).of_eq (by simp)

theorem pzeros : Primrec (fun n : ℕ => List.replicate n (0 : ℤ)) := by
  have h : Primrec₂ (fun (_ : ℕ) (l : List ℤ) => (0 : ℤ) :: l) :=
    list_cons.comp (Primrec.const 0) snd
  apply (Primrec.nat_rec₁ [] h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons (0 : ℤ)) ih

theorem pstart : Primrec start :=
  (Primrec.const 0).pair (pzeros.comp list_length)

theorem pfinish : Primrec finish :=
  (Primrec.const 2).pair (pzeros.comp list_length)

variable (padd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ))
variable (pmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
include padd pmul

abbrev StepArgs := List ℤ × State × ℤ

theorem pdigit : Primrec (fun t : StepArgs => digit t.1 t.2.1.2 t.2.2) :=
  padd.comp
    ((list_getD 0).comp (snd.comp (fst.comp snd)) (Primrec.const 0))
    (pmul.comp ((list_getD 0).comp fst (Primrec.const 0)) (snd.comp snd))

theorem pshift : Primrec (fun t : StepArgs => shift t.1 t.2.1.2 t.2.2) := by
  apply list_map (list_range.comp (list_length.comp fst))
  have pi : Primrec (fun t : StepArgs × ℕ => t.2 + 1) :=
    Primrec.succ.comp snd
  have pa : Primrec (fun t : StepArgs × ℕ => t.1.1) := fst.comp fst
  have pr : Primrec (fun t : StepArgs × ℕ => t.1.2.1.2) := snd.comp (fst.comp (snd.comp fst))
  have pv : Primrec (fun t : StepArgs × ℕ => t.1.2.2) := snd.comp (snd.comp fst)
  exact (padd.comp ((list_getD 0).comp pr pi) (pmul.comp ((list_getD 0).comp pa pi) pv)).to₂

instance (p : ℕ) (d : ℤ) : Decidable (allowed p d) := by
  unfold allowed
  infer_instance

omit padd pmul in
theorem pallowed : PrimrecRel allowed := by
  have h₀ : PrimrecPred (fun t : ℕ × ℤ => t.1 = 0) :=
    Primrec.eq.comp fst (Primrec.const 0)
  have h₁ : PrimrecPred (fun t : ℕ × ℤ => t.2 = 1) :=
    Primrec.eq.comp snd (Primrec.const 1)
  have h₂ : PrimrecPred (fun t : ℕ × ℤ => t.2 = 0 ∨ t.2 = -1) :=
    (Primrec.eq.comp snd (Primrec.const 0)).or (Primrec.eq.comp snd (Primrec.const (-1)))
  refine ((h₀.and h₁).or (h₀.not.and h₂)).of_eq ?_
  rintro ⟨p, d⟩
  by_cases hp : p = 0 <;> simp [allowed, hp]

omit padd pmul in
theorem pphaseAfter : Primrec₂ phaseAfter :=
  Primrec.ite ((Primrec.eq.comp fst (Primrec.const 2)).or
    (Primrec.eq.comp snd (Primrec.const (-1)))) (Primrec.const 2) (Primrec.const 1)

theorem pstep : Primrec (fun t : StepArgs => step t.1 t.2.1 t.2.2) :=
  (pphaseAfter.comp (fst.comp (fst.comp snd)) (pdigit padd pmul)).pair (pshift padd pmul)

omit padd pmul in
theorem pvalid : PrimrecPred (fun t : List ℤ × ℕ × State => valid t.1 t.2.1 t.2.2) := by
  let T := List ℤ × ℕ × State
  have hp : PrimrecPred (fun t : T => t.2.2.1 < 3) :=
    nat_lt.comp (fst.comp (snd.comp snd)) (Primrec.const 3)
  have hl : PrimrecPred (fun t : T => t.2.2.2.length = t.1.length) :=
    Primrec.eq.comp (list_length.comp (snd.comp (snd.comp snd))) (list_length.comp fst)
  have hb : PrimrecRel (fun (z : ℤ) (b : ℕ) => z.natAbs ≤ b) :=
    nat_le.comp (pnatAbs.comp fst) snd
  refine (hp.and (hl.and (hb.forall_mem_list.comp (snd.comp (snd.comp snd)) (fst.comp snd)))).of_eq ?_
  rintro ⟨a, k, s⟩
  simp only [valid, ← Int.natCast_natAbs, Nat.cast_le]

theorem pchoices : Primrec choices := by
  unfold choices
  apply list_map (list_range.comp (Primrec.succ.comp (nat_mul.comp (Primrec.const 2) Primrec.id)))
  refine (padd.comp (pcast.comp snd) (pmul.comp (Primrec.const (-1)) (pcast.comp fst))).to₂.of_eq ?_
  intro b i
  change (i : ℤ) + (-1) * (b : ℤ) = (i : ℤ) - (b : ℤ)
  ring

instance (a : List ℤ) (k : ℕ) (s : State) : Decidable (valid a k s) := by
  unfold valid
  infer_instance

instance (a : List ℤ) (b k : ℕ) (l : List State) : Decidable (closed a b k l) := by
  unfold closed
  infer_instance

abbrev ClosedArgs := List ℤ × ℕ × ℕ × List State

def gate (v : ℤ) (s : State) (t : ClosedArgs) : Prop :=
  allowed s.1 (digit t.1 s.2 v) → valid t.1 t.2.2.1 (step t.1 s v) →
    step t.1 s v ∈ t.2.2.2

omit padd pmul in
theorem gate_logic (p q r : Prop) : (¬p ∨ (¬q ∨ r)) ↔ (p → q → r) := by
  tauto

theorem pgate : PrimrecRel (fun (v : ℤ) (st : State × ClosedArgs) => gate v st.1 st.2) := by
  let U := ℤ × State × ClosedArgs
  have ua : Primrec (fun u : U => u.2.2.1) := fst.comp (snd.comp snd)
  have uk : Primrec (fun u : U => u.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have ul : Primrec (fun u : U => u.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have us : Primrec (fun u : U => u.2.1) := fst.comp snd
  have uv : Primrec (fun u : U => u.1) := fst
  have ut := ua.pair (us.pair uv)
  have un : Primrec (fun u : U => step u.2.2.1 u.2.1 u.1) := (pstep padd pmul).comp ut
  have hd : PrimrecPred (fun u : U => allowed u.2.1.1 (digit u.2.2.1 u.2.1.2 u.1)) :=
    pallowed.comp (fst.comp us) ((pdigit padd pmul).comp ut)
  have hb : PrimrecPred (fun u : U => valid u.2.2.1 u.2.2.2.2.1 (step u.2.2.1 u.2.1 u.1)) :=
    pvalid.comp (ua.pair (uk.pair un))
  have hm : PrimrecPred (fun u : U => step u.2.2.1 u.2.1 u.1 ∈ u.2.2.2.2.2) :=
    pmem.comp un ul
  exact (hd.not.or (hb.not.or hm)).of_eq fun _ => gate_logic _ _ _

theorem pclosure : PrimrecRel (fun (s : State) (t : ClosedArgs) =>
    ∀ v ∈ choices t.2.1, gate v s t) := by
  have hb : Primrec (fun t : State × ClosedArgs => t.2.2.1) :=
    fst.comp (snd.comp snd)
  exact ((pgate padd pmul).forall_mem_list).comp
    ((pchoices padd pmul).comp hb) Primrec.id

theorem pclosed : PrimrecPred (fun t : ClosedArgs =>
    closed t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have pl : Primrec (fun t : ClosedArgs => t.2.2.2) := snd.comp (snd.comp snd)
  have hstart : PrimrecPred (fun t : ClosedArgs => start t.1 ∈ t.2.2.2) :=
    pmem.comp (pstart.comp fst) pl
  have hfinish : PrimrecPred (fun t : ClosedArgs => finish t.1 ∉ t.2.2.2) :=
    (pmem.comp (pfinish.comp fst) pl).not
  exact hstart.and (hfinish.and ((pclosure padd pmul).forall_mem_list.comp pl Primrec.id))

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H1
namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H1

def convolution (a t : List ℤ) (k : ℕ) : ℤ :=
  ((List.range (k + 1)).map (fun i => a.getD i 0 * t.getD (k - i) 0)).sum

def productMass (a t : List ℤ) : ℕ :=
  ((List.range (a.length + t.length)).map (fun i => (convolution a t i).natAbs)).sum

def polyMass (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

def dominant (p : Polynomial ℤ) : Prop :=
  ∃ k, (∑ i ∈ p.support.erase k, |p.coeff i|) < |p.coeff k|

def certified (a : List ℤ) (b : ℕ) : Prop :=
  ∃ t : Polynomial ℤ, dominant (poly a * t) ∧ polyMass t ≤ (b : ℤ)

def lead (a : List ℤ) : ℤ :=
  a.foldr (fun z l => if l = 0 then z else l) 0

def units (a : List ℤ) : Prop :=
  (a.getD 0 0 = 1 ∨ a.getD 0 0 = -1) ∧ (lead a = 1 ∨ lead a = -1)

def eligible (a : List ℤ) : Prop :=
  units a ∧ a.sum ≠ 0 ∧ ¬ a.sum * lead a < 0

instance (a : List ℤ) : Decidable (eligible a) := by
  unfold eligible units
  infer_instance

abbrev CertData := List ℤ × ℕ × ℕ × List State

def test (a : List ℤ) (c : CertData) : Prop :=
  mass c.1 ≤ c.2.2.1 ∧ productMass a c.1 < 2 * (convolution a c.1 c.2.1).natAbs ∧
    closed a c.2.2.1 (1 + c.2.2.1 * mass a) c.2.2.2

theorem sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem coeff_convolution (a t : List ℤ) (k : ℕ) :
    (poly a * poly t).coeff k = convolution a t k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolution, sum_range]
  simp only [coeff_list]

theorem coeff_convolution_zero (a t : List ℤ) (k : ℕ) (hk : a.length + t.length ≤ k) :
    (poly a * poly t).coeff k = 0 := by
  rw [coeff_convolution, convolution, sum_range]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i < a.length
  · rw [List.getD_eq_default _ _ (by omega : t.length ≤ k - i), mul_zero]
  · rw [List.getD_eq_default _ _ (by omega : a.length ≤ i), zero_mul]

theorem mass_support {p : Polynomial ℤ} {n : ℕ} (h : ∀ j, n ≤ j → p.coeff j = 0) :
    polyMass p = ∑ i ∈ Finset.range n, |p.coeff i| := by
  unfold polyMass
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (by
      by_contra! hc
      exact (mem_support_iff.mp hi) (h i hc))
  · intro i _ hi
    simp [notMem_support_iff.mp hi]

theorem mass_poly (a : List ℤ) : polyMass (poly a) = (mass a : ℤ) := by
  rw [mass_support (fun j hj => by rw [coeff_list, List.getD_eq_default _ _ hj]), mass_eq]
  simp [coeff_list]

theorem mass_product (a t : List ℤ) :
    polyMass (poly a * poly t) = (productMass a t : ℤ) := by
  rw [mass_support (coeff_convolution_zero a t), productMass, sum_range, Nat.cast_sum]
  simp [coeff_convolution]

theorem dominant_iff (p : Polynomial ℤ) (j : ℕ) :
    (∑ i ∈ p.support.erase j, |p.coeff i|) < |p.coeff j| ↔
      polyMass p < 2 * |p.coeff j| := by
  unfold polyMass
  by_cases hj : j ∈ p.support
  · have h := Finset.sum_erase_add (s := p.support) (fun i => |p.coeff i|) hj
    omega
  · have he := notMem_support_iff.mp hj
    simp [he]

theorem poly_surj (p : Polynomial ℤ) : ∃ a, poly a = p := by
  refine ⟨List.ofFn (n := p.natDegree + 1) (fun i => p.coeff i), ?_⟩
  ext k
  rw [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem test_iff (a : List ℤ) :
    (∃ c, test a c) ↔ ∃ b, certified a b ∧ ¬ small a b := by
  constructor
  · rintro ⟨⟨t, j, b, l⟩, hm, hd, hl⟩
    refine ⟨b, ⟨poly t, ⟨j, (dominant_iff _ _).2 ?_⟩, ?_⟩, ?_⟩
    · rw [mass_product, coeff_convolution, ← Int.natCast_natAbs]
      exact_mod_cast hd
    · rw [mass_poly]
      exact_mod_cast hm
    · exact (graph_iff le_rfl).1 ⟨l, hl⟩
  · rintro ⟨b, ⟨t, ⟨j, hj⟩, hm⟩, hn⟩
    obtain ⟨t, rfl⟩ := poly_surj t
    obtain ⟨l, hl⟩ := (graph_iff (k := 1 + b * mass a) le_rfl).2 hn
    refine ⟨(t, j, b, l), ?_, ?_, hl⟩
    · rw [mass_poly] at hm
      exact_mod_cast hm
    · have hd := (dominant_iff _ _).1 hj
      rw [mass_product, coeff_convolution, ← Int.natCast_natAbs] at hd
      exact_mod_cast hd

variable (padd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ))
variable (pmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
include padd pmul

theorem pconvolution : Primrec₂ (fun (ab : List ℤ × List ℤ) (k : ℕ) => convolution ab.1 ab.2 k) := by
  apply (plist_sum padd).comp
  apply list_map (list_range.comp (Primrec.succ.comp snd))
  exact (pmul.comp
    ((list_getD 0).comp (fst.comp (fst.comp fst)) snd)
    ((list_getD 0).comp (snd.comp (fst.comp fst)) (nat_sub.comp (snd.comp fst) snd))).to₂

theorem pproductMass : Primrec₂ productMass := by
  apply (plist_sum nat_add).comp
  apply list_map (list_range.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd)))
  exact (pnatAbs.comp ((pconvolution padd pmul).comp fst snd)).to₂

omit padd pmul in
theorem plead : Primrec lead :=
  list_foldr Primrec.id (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (Primrec.const 0))
      (fst.comp snd) (snd.comp snd)).to₂

theorem peligible (hu : PrimrecPred units) : PrimrecPred eligible := by
  have hp := plist_sum padd
  have hn := (Primrec.eq.comp hp (Primrec.const 0)).not
  exact hu.and (hn.and ((ppred_neg.comp (pmul.comp hp plead)).not))

instance (a : List ℤ) (c : CertData) : Decidable (test a c) := by
  unfold test
  infer_instance

theorem ptest : PrimrecRel test := by
  let T := List ℤ × CertData
  have pa : Primrec (fun x : T => x.1) := fst
  have pt : Primrec (fun x : T => x.2.1) := fst.comp snd
  have pj : Primrec (fun x : T => x.2.2.1) := fst.comp (snd.comp snd)
  have pb : Primrec (fun x : T => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have pl : Primrec (fun x : T => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hk := nat_add.comp (Primrec.const 1) (nat_mul.comp pb (pmass.comp pa))
  have h1 := nat_le.comp (pmass.comp pt) pb
  have h2 := nat_lt.comp ((pproductMass padd pmul).comp pa pt)
    (nat_mul.comp (Primrec.const 2) (pnatAbs.comp ((pconvolution padd pmul).comp (pa.pair pt) pj)))
  have h3 := (pclosed padd pmul).comp (pa.pair (pb.pair (hk.pair pl)))
  exact h1.and (h2.and h3)

theorem re_test : REPred (fun a => ∃ c, test a c) := by
  let runs : List ℤ → ℕ → Bool := fun a n =>
    Option.casesOn (decode (α := CertData) n) false (fun c => decide (test a c))
  have hp : Primrec₂ runs :=
    option_casesOn (Primrec.decode.comp snd) (Primrec.const false)
      ((ptest padd pmul).decide.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hsearch : Partrec (fun a => Nat.rfind fun n => Part.some (runs a n)) :=
    Partrec.rfind hp.to_comp.partrec.to₂
  refine hsearch.dom_re.of_eq fun a => ?_
  constructor
  · intro ha
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp ha
    have ht : true = runs a n := Part.mem_some_iff.mp hn
    change true = Option.casesOn (decode (α := CertData) n) false
      (fun c => decide (test a c)) at ht
    cases he : decode (α := CertData) n with
    | none => rw [he] at ht; contradiction
    | some c =>
      rw [he] at ht
      exact ⟨c, of_decide_eq_true ht.symm⟩
  · rintro ⟨c, hc⟩
    apply Nat.rfind_dom.mpr
    refine ⟨encode c, ?_, fun {_} _ => Part.some_dom _⟩
    apply Part.mem_some_iff.mpr
    change true = Option.casesOn (decode (encode c)) false (fun w => decide (test a w))
    rw [encodek]
    exact (decide_eq_true hc).symm

theorem re_negative (hu : PrimrecPred units) :
    REPred (fun a => eligible a ∧ ∃ b, certified a b ∧ ¬ small a b) := by
  have he := peligible padd pmul hu
  have h := Partrec.cond he.decide.to_comp (re_test padd pmul) Partrec.none
  refine h.dom_re.of_eq fun a => ?_
  by_cases ha : eligible a
  · have dom (p : Prop) : (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
      ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
    simp only [ha, decide_true, Bool.cond_true, dom, true_and]
    exact test_iff a
  · simp [ha]

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H1

open OMA.P_mo_50022_R1_H2_R1_H3_R1_H1 OMA.R_mo_50022_R1_H2_R1 in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1.H1 := by
  change REPred (fun a : List ℤ => eligible a ∧ ∃ b, certified a b ∧ ¬ small a b)
  have hu : PrimrecPred units := primrec_unit
  exact re_negative primrec_int_add primrec_int_mul hu
