import OMAReductions.R_OeisA71524_conjecture1_R3
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/OeisA71524.conjecture1.R3.H3

namespace OMA.R_OeisA71524_conjecture1_R3_H3_R1

open Matrix

def H1 : Prop := ∀ m b : ℕ, b ≤ 1 → 60 < 2*m+b →
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  ∀ j : Fin m, j.val = 0 →
    ∃ (r : Fin m → ℤ) (d : ℤ), d ≠ 0 ∧
      ∀ k : Fin m, ∑ i, r i * A i k = if k = j then d else 0

def H2 : Prop := ∀ m b : ℕ, b ≤ 1 → 60 < 2*m+b →
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  ∀ j : Fin m, 5 ∣ 2*j.val+2 →
    ∃ (r : Fin m → ℤ) (d : ℤ), d ≠ 0 ∧
      ∀ k : Fin m, k.val ≠ 0 → ∑ i, r i * A i k = if k = j then d else 0

section Helpers

private def board (m b : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0

private def Sep {I J : Type} [Fintype I] [DecidableEq J]
    (M : Matrix I J ℤ) (j : J) : Prop :=
  ∃ (r : I → ℤ) (d : ℤ), d ≠ 0 ∧
    ∀ k, ∑ i, r i * M i k = if k = j then d else 0

private lemma clearDen {I : Type} [Fintype I] [DecidableEq I] (q : I → ℚ) :
    ∃ (D : ℤ) (z : I → ℤ), D ≠ 0 ∧ ∀ i, (z i : ℚ) = D * q i := by
  let a (i : I) : ℤ := (q i).den
  refine ⟨∏ i, a i, fun i => (∏ k ∈ Finset.univ.erase i, a k) * (q i).num,
    Finset.prod_ne_zero_iff.mpr (fun i _ => ?_), ?_⟩
  · unfold a
    exact_mod_cast (q i).den_ne_zero
  intro i
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
  rw [Int.cast_mul, Int.cast_mul, mul_comm (↑(a i) : ℚ), mul_assoc]
  simp only [a, Int.cast_natCast]
  rw [mul_comm (↑(q i).den : ℚ) (q i), Rat.mul_den_eq_num]

-- Extend evaluation from the image by choosing representatives modulo a complement.
private lemma factorEval {I J : Type} (T : (J → ℚ) →ₗ[ℚ] (I → ℚ)) (j : J)
    (h : ∀ x, T x = 0 → x j = 0) :
    ∃ g : (I → ℚ) →ₗ[ℚ] ℚ, ∀ x, g (T x) = x j := by
  obtain ⟨W, hw⟩ := (LinearMap.range T).exists_isCompl
  have rep (y : I → ℚ) : ∃ x, y - T x ∈ W := by
    have hy : y ∈ LinearMap.range T ⊔ W := by rw [hw.sup_eq_top]; trivial
    obtain ⟨_, ⟨x, rfl⟩, w, wh, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨x, by rw [add_comm, add_sub_cancel_right]; exact wh⟩
  choose p hp using rep
  have uniq (y : I → ℚ) (x : J → ℚ) (hx : y - T x ∈ W) : p y j = x j := by
    have ht : T (p y - x) ∈ W := by
      rw [map_sub, show T (p y) - T x = (y - T x) - (y - T (p y)) by abel]
      exact W.sub_mem hx (hp y)
    have hz := h (p y - x) (Submodule.disjoint_def.mp hw.disjoint _
      (show T (p y - x) ∈ LinearMap.range T from ⟨_, rfl⟩) ht)
    exact sub_eq_zero.mp (show p y j - x j = 0 from hz)
  refine ⟨{ toFun := fun y => p y j
            map_add' := ?_
            map_smul' := ?_ }, fun x => uniq (T x) x (by simp)⟩
  · intro y z
    apply uniq (y + z) (p y + p z)
    rw [map_add, add_sub_add_comm]
    exact W.add_mem (hp y) (hp z)
  · intro c y
    apply uniq (c • y) (c • p y)
    rw [map_smul, ← smul_sub]
    exact W.smul_mem c (hp y)

private theorem sep_iff {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I J ℤ) (j : J) :
    (∀ x : J → ℤ, M *ᵥ x = 0 → x j = 0) ↔ Sep M j := by
  constructor
  · intro h
    let B : Matrix I J ℚ := fun i k => M i k
    let T := B.mulVecLin
    have ht (x : J → ℚ) (hx : T x = 0) : x j = 0 := by
      obtain ⟨D, z, hd, hz⟩ := clearDen x
      have hm : M *ᵥ z = 0 := by
        funext i
        apply Int.cast_injective (α := ℚ)
        have hi : ∑ k, B i k * x k = 0 := congrFun hx i
        change ((∑ k, M i k * z k : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
        push_cast
        rw [← mul_zero (D : ℚ), ← hi, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hz]
        dsimp [B]
        ring
      have hj := hz j
      rw [h z hm, Int.cast_zero] at hj
      exact (mul_eq_zero.mp hj.symm).resolve_left (by exact_mod_cast hd)
    obtain ⟨g, hg⟩ := factorEval T j ht
    let e (i : I) : I → ℚ := Pi.single i 1
    obtain ⟨D, r, hd, hr⟩ := clearDen (fun i => g (e i))
    refine ⟨r, D, hd, fun k => ?_⟩
    have col : T (Pi.single k 1) = ∑ i, B i k • e i := by
      funext l
      change (∑ a, B l a * (Pi.single k (1 : ℚ) : J → ℚ) a) = _
      simp [Finset.sum_apply, e, Pi.single_apply, mul_ite]
    have hh := hg (Pi.single k 1)
    rw [col, map_sum] at hh
    simp only [map_smul, smul_eq_mul, Pi.single_apply] at hh
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero]
    calc
      _ = (D : ℚ) * ∑ i, B i k * g (e i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Int.cast_mul, hr]
        dsimp [B]
        ring
      _ = _ := by rw [hh]; simp [eq_comm, mul_ite]
  · rintro ⟨r, d, hd, hr⟩ x hx
    have hz : d * x j = 0 := by
      calc
        _ = ∑ k, (∑ i, r i * M i k) * x k := by simp [hr, ite_mul]
        _ = ∑ i, r i * (M *ᵥ x) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by simp [hx]
    exact (mul_eq_zero.mp hz).resolve_left hd

private lemma residue (t : ℕ) : t^2 % 5 = 0 ↔ 5 ∣ t := by
  rw [pow_two, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero]
  have h := Nat.mod_lt t (by decide : 0 < 5)
  generalize t % 5 = a at *
  interval_cases a <;> decide

private def selected {m : ℕ} (j : Fin m) := j.val = 0 ∨ 5 ∣ 2*j.val+2

private lemma splitKernel :
    OMA.R_OeisA71524_conjecture1_R3.H3 ↔
    ∀ m b, b ≤ 1 → 28 < 2*m+b → ∀ j : Fin m, selected j → Sep (board m b) j := by
  classical
  constructor
  · intro h m b hb hn j hj
    apply (sep_iff _ _).mp
    intro x hx
    let u := fun k : Fin m => if selected k then x k else 0
    have hu : u = 0 := by
      apply h m b hb hn u (x - u)
      · intro k hk hc
        exact if_neg (fun hs : selected k => hc ((residue _).mpr (hs.resolve_left hk)))
      · intro k hk
        have hs : selected k := hk.imp_right (residue _).mp
        simp [u, hs]
      · rw [show u + (x - u) = x by abel]
        exact hx
    simpa [u, hj] using congrFun hu j
  · intro h m b hb hn
    dsimp only
    intro u v hu hv hx
    funext j
    by_cases hj : selected j
    · have hz := (sep_iff _ _).mpr (h m b hb hn j hj) (u + v) hx
      simpa [hv j (hj.imp_right (residue _).mpr)] using hz
    · exact hu j (fun hz => hj (.inl hz)) (fun hc => hj (.inr ((residue _).mp hc)))

-- Every forbidden pair of square classes has the same exception.
private lemma forbidden {m b : ℕ} (i j : Fin m)
    (h : (((2*(i.val+b)+1)^2 % 5) + ((2*j.val+2)^2 % 5)) % 5 = 0) :
    board m b i j = if i.val+b = 0 ∧ j.val = 0 then 1 else 0 := by
  unfold board
  split_ifs with hp he he
  · rfl
  · have hd : 5 ∣ (2*(i.val+b)+1)^2 + (2*j.val+2)^2 :=
      Nat.dvd_iff_mod_eq_zero.mpr ((Nat.add_mod _ _ _).trans h)
    have eq := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
    by_cases hi : i.val+b = 0
    · have ht := Nat.pow_le_pow_left (show 4 ≤ 2*j.val+2 by omega) 2
      omega
    · have ht := Nat.pow_le_pow_left (show 3 ≤ 2*(i.val+b)+1 by omega) 2
      omega
  · rw [he.1, he.2] at hp
    exact (hp (by decide)).elim
  · rfl

private lemma zeroBlocks {m b : ℕ} (i j : Fin m) (hj : j.val ≠ 0)
    (h : ((2*(i.val+b)+1)^2 % 5 = 0 ∧ (2*j.val+2)^2 % 5 = 0) ∨
         ((2*(i.val+b)+1)^2 % 5 = 1 ∧ (2*j.val+2)^2 % 5 = 4) ∨
         ((2*(i.val+b)+1)^2 % 5 = 4 ∧ (2*j.val+2)^2 % 5 = 1)) :
    board m b i j = 0 := by
  rw [forbidden (b := b) i j (by omega), if_neg (by simp [hj])]

private lemma firstColumn {m b : ℕ} (i z : Fin m) (hz : z.val = 0)
    (hi : (2*(i.val+b)+1)^2 % 5 = 1) :
    board m b i z = if i.val+b = 0 then 1 else 0 := by
  rw [forbidden (b := b) i z (by rw [hi, hz]; decide)]
  simp [hz]

private lemma tail (ha : H1) (hr : H2) (m b : ℕ) (hb : b ≤ 1)
    (hn : 60 < 2*m+b) (j : Fin m) (hj : selected j) : Sep (board m b) j := by
  by_cases hzero : j.val = 0
  · exact ha m b hb hn j hzero
  let z : Fin m := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  obtain ⟨a, c, hc, ha'⟩ := ha m b hb hn z hz
  obtain ⟨r, d, hd, hr'⟩ := hr m b hb hn j (hj.resolve_left hzero)
  change ∀ k, ∑ i, a i * board m b i k = if k = z then c else 0 at ha'
  change ∀ k : Fin m, k.val ≠ 0 → ∑ i, r i * board m b i k = if k = j then d else 0 at hr'
  let t := ∑ i : Fin m, r i *
    (if (2*(i.val+b)+1)^2 % 5 = 1 then
      (if i.val+b = 0 then (1 : ℤ) else 0) else board m b i z)
  have ht : ∑ i, r i * board m b i z = t := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (2*(i.val+b)+1)^2 % 5 = 1
    · rw [if_pos hi, firstColumn i z hz hi]
    · rw [if_neg hi]
  refine ⟨fun i => c * r i - t * a i, c*d, mul_ne_zero hc hd, fun k => ?_⟩
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ha']
  by_cases hk : k = z
  · subst k
    have hne : z ≠ j := fun e => hzero (e ▸ hz)
    rw [ht, if_pos rfl, if_neg hne]
    ring
  · rw [hr' k (fun e => hk (Fin.ext (e.trans hz.symm))), if_neg hk]
    split <;> ring

-- Trial divisors up to 84 suffice on the entire table. Outside it use the
-- ordinary predicate so the specification needs no size hypothesis.
private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 7081 then
    decide (2 ≤ n) && (List.range 83).all (fun a => decide (n ≤ a+2 ∨ n % (a+2) ≠ 0))
  else decide n.Prime

private lemma isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split
  · rename_i hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨h2, h⟩
      have large (d : ℕ) (hd : d ∣ n) (hl : 2 ≤ d) (hu : d < n) : 85 ≤ d := by
        by_contra! hs
        have hh := h (d-2) (by omega)
        rw [Nat.sub_add_cancel hl] at hh
        exact (hh.resolve_left (by omega)) (Nat.dvd_iff_mod_eq_zero.mp hd)
      refine Nat.prime_def_lt.mpr ⟨h2, ?_⟩
      intro d hd dv
      by_contra hne
      have hpos := Nat.pos_of_dvd_of_pos dv (by omega)
      have hbig := large d dv (by omega) hd
      obtain ⟨e, he⟩ := dv
      have he2 : 2 ≤ e := by
        by_contra! hh
        interval_cases e <;> simp at he <;> omega
      have heL : e < n := by nlinarith
      have heb := large e ⟨d, by rw [he, mul_comm]⟩ he2 heL
      nlinarith
    · intro hp
      refine ⟨hp.two_le, fun a _ => or_iff_not_imp_left.mpr ?_⟩
      intro hlt he
      have := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
      omega
  · simp

private def primeRows : List ℕ :=
  [201988823, 302809625, 307477903, 319030073, 136384722,
   222908998, 815064633, 140878915, 563873081, 23202516,
   6361106, 547145512, 508837094, 318801425, 543899798,
   622875286, 34120201, 42147209, 847831305, 157876368,
   744559170, 563635256, 33915081, 276842009, 7029382,
   151519938, 294445616, 269521006, 50365449, 86579796]

private def primeBit (u v : ℕ) := (primeRows.getD u 0).testBit v

set_option maxHeartbeats 4000000 in
private lemma primeTable_ok : ∀ u v : Fin 30, primeBit u.val v.val = true ↔
    ((2*u.val+1)^2 + (2*v.val+2)^2).Prime := by
  have h : ((List.range 30).all fun u => (List.range 30).all fun v =>
      primeBit u v == isPrimeFast ((2*u+1)^2 + (2*v+2)^2)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro u v
  rw [h _ u.isLt _ v.isLt, isPrimeFast_iff]

private def dotRow (b : ℕ) (r : List ℤ) (k : ℕ) : ℤ :=
  ((List.range r.length).map fun i =>
    if primeBit (i+b) k then r.getD i 0 else 0).sum

private def checkCert (m b j : ℕ) (d : ℤ) (r : List ℤ) : Bool :=
  (r.length == m) && (d != 0) &&
    ((List.range m).all fun k => dotRow b r k == (if k == j then d else 0))

private lemma rangeSum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma checkCert_sound {m b : ℕ} (hb : b ≤ 1) (hn : 2*m+b ≤ 60)
    (j : Fin m) (d : ℤ) (r : List ℤ) (h : checkCert m b j.val d r = true) :
    d ≠ 0 ∧ ∀ k : Fin m, ∑ i : Fin m, r.getD i.val 0 * board m b i k =
      if k = j then d else 0 := by
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.2, fun k => ?_⟩
  have hk := h.2 k.val k.isLt
  unfold dotRow at hk
  rw [h.1.1, rangeSum] at hk
  rw [← Fin.sum_univ_eq_sum_range] at hk
  refine Eq.trans ?_ (hk.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    have ht := primeTable_ok ⟨i.val+b, by omega⟩ ⟨k.val, by omega⟩
    dsimp only at ht
    simp [board, ht, mul_ite]
  · simp [Fin.ext_iff]

private lemma fromCert {m b : ℕ} (hb : b ≤ 1) (hn : 2*m+b ≤ 60)
    (j : Fin m) (d : ℤ) (r : List ℤ) (h : checkCert m b j.val d r = true) :
    Sep (board m b) j :=
  ⟨fun i => r.getD i.val 0, d, checkCert_sound hb hn j d r h⟩

set_option maxHeartbeats 2000000 in
private lemma order29 (j : Fin 14) (hj : selected j) : Sep (board 14 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e
  · refine fromCert (m := 14) (b := 1) (by decide) (by decide) j 2 [1, 0, 1, 0, 0, -1, 0, 0, -1, -1, -1, 1, 1, 0] ?_
    rw [e]
    decide
  · refine fromCert (m := 14) (b := 1) (by decide) (by decide) j 6 [-3, 0, -1, 0, 0, 3, 0, 2, 3, 3, -1, -3, -1, 0] ?_
    rw [e]
    decide
  · refine fromCert (m := 14) (b := 1) (by decide) (by decide) j 3 [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 1, 0, 1, 0] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order30 (j : Fin 15) (hj : selected j) : Sep (board 15 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 15) (b := 0) (by decide) (by decide) j 4 [3, -1, 0, 0, 0, 0, 1, 0, 1, -2, -2, -1, -1, 0, 0] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 0) (by decide) (by decide) j 4 [-1, -1, 0, 0, 0, 0, 1, 0, 1, 2, 2, -1, -1, 0, 0] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 0) (by decide) (by decide) j 4 [-1, 1, 0, 2, 0, 0, -1, 0, -3, 0, 0, 1, 1, 2, 0] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 0) (by decide) (by decide) j 4 [3, -3, 0, -2, 0, 0, 3, 0, 1, 0, 0, 1, -3, -2, 0] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order31 (j : Fin 15) (hj : selected j) : Sep (board 15 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 15) (b := 1) (by decide) (by decide) j 7 [-4, 6, 9, 9, 9, 4, -12, -11, -8, -5, -4, 2, 15, 12, -21] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 1) (by decide) (by decide) j 7 [-1, -2, -3, -3, -3, 1, 4, 6, 5, 4, -1, -3, -5, -4, 7] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 1) (by decide) (by decide) j 14 [5, -4, 1, -6, -6, -5, 8, -2, 3, 1, 5, 1, -3, -8, 14] ?_
    rw [e]
    decide
  · refine fromCert (m := 15) (b := 1) (by decide) (by decide) j 14 [-15, 12, 11, 18, 18, 15, -24, -22, -9, -3, -1, -3, 23, 24, -42] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order32 (j : Fin 16) (hj : selected j) : Sep (board 16 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 16) (b := 0) (by decide) (by decide) j 9 [5, -3, 2, 3, 3, 3, 3, -4, -2, -6, -5, -3, -1, 5, 4, -7] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 0) (by decide) (by decide) j 9 [-4, -3, 2, 3, 3, 3, 3, -4, -2, 3, 4, -3, -1, 5, 4, -7] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 0) (by decide) (by decide) j 6 [2, 3, -4, -3, -6, -6, -3, 8, 4, 3, 1, 3, -1, -7, -8, 14] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 0) (by decide) (by decide) j 18 [10, -15, 4, -3, 6, 6, 15, -8, -4, -3, -1, 3, -11, 1, 8, -14] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order33 (j : Fin 16) (hj : selected j) : Sep (board 16 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 16) (b := 1) (by decide) (by decide) j 4 [7, 2, 3, -2, -2, 3, 6, -2, -1, -5, -3, -1, -5, -6, 8, -10] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 1) (by decide) (by decide) j 1 [-2, 0, 0, 1, 1, 0, -2, 0, 0, 1, 0, 0, 2, 2, -3, 2] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 1) (by decide) (by decide) j 4 [7, -2, -1, -6, -6, -1, 10, 2, 3, -1, 1, -1, -9, -10, 16, -6] ?_
    rw [e]
    decide
  · refine fromCert (m := 16) (b := 1) (by decide) (by decide) j 4 [5, 2, 1, -2, -2, 5, 6, -2, 1, -3, -1, -3, -7, -6, 8, -10] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order34 (j : Fin 17) (hj : selected j) : Sep (board 17 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 17) (b := 0) (by decide) (by decide) j 15 [7, 0, 4, 6, 3, 3, 6, -2, -4, -9, -10, -6, -2, 4, 2, -5, -6] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 0) (by decide) (by decide) j 5 [-4, 5, 2, 3, -1, -1, 3, 4, -2, 3, 0, -3, -1, -3, -4, 5, -8] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 0) (by decide) (by decide) j 1 [1, -2, -1, -1, 0, 0, -1, -1, 1, 0, 1, 1, 0, 1, 1, -1, 3] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 0) (by decide) (by decide) j 3 [1, 0, 1, 0, 0, 0, 3, 1, -1, 0, -1, 0, -2, -2, -1, 1, -3] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order35 (j : Fin 17) (hj : selected j) : Sep (board 17 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 17) (b := 1) (by decide) (by decide) j 6 [4, 2, 5, 0, 1, 3, 2, -4, -3, -5, -4, 0, 0, -1, 1, -7, 1] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 1) (by decide) (by decide) j 7 [-1, 2, -1, 1, -1, 3, 0, 2, 3, 2, -1, -3, -1, -2, 1, -2, -2] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 1) (by decide) (by decide) j 14 [-8, -12, -1, -6, -1, -11, 0, 2, 3, 9, 6, 4, 6, 5, 1, 19, 5] ?_
    rw [e]
    decide
  · refine fromCert (m := 17) (b := 1) (by decide) (by decide) j 42 [20, 16, 13, -6, -1, 45, 28, -26, 3, -19, -8, -24, -36, -23, 29, -65, 5] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order36 (j : Fin 18) (hj : selected j) : Sep (board 18 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 18) (b := 0) (by decide) (by decide) j 39 [7, 16, 12, 26, 3, 7, 18, 6, -20, -21, -30, -22, -2, 4, -2, -1, -34, 4] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 0) (by decide) (by decide) j 13 [-2, 1, 4, 0, 1, -2, 6, 2, 2, 6, 3, -3, -5, -3, -5, 4, -7, -3] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 0) (by decide) (by decide) j 13 [-1, -6, -11, 0, -6, -1, -10, 1, 1, 3, 8, 5, 4, 5, 4, 2, 16, 5] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 0) (by decide) (by decide) j 39 [-1, 20, 15, 13, -6, -1, 42, 27, -25, 3, -18, -8, -22, -34, -22, 28, -62, 5] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order37 (j : Fin 18) (hj : selected j) : Sep (board 18 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 18) (b := 1) (by decide) (by decide) j 3 [5, 16, 9, 4, 0, 17, 8, -8, 0, -12, -6, -12, -11, -12, 8, -22, -4, -7] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 1) (by decide) (by decide) j 1 [-1, -4, -2, -1, 0, -4, -2, 2, 0, 3, 1, 3, 3, 3, -2, 5, 1, 2] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 1) (by decide) (by decide) j 1 [-1, -3, -1, -1, 0, -3, -1, 1, 0, 2, 1, 2, 2, 2, -1, 4, 1, 1] ?_
    rw [e]
    decide
  · refine fromCert (m := 18) (b := 1) (by decide) (by decide) j 3 [1, -1, 0, -1, 0, 1, 1, -1, 0, 0, 0, 0, -1, 0, 1, -2, 1, 1] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order38 (j : Fin 19) (hj : selected j) : Sep (board 19 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 19) (b := 0) (by decide) (by decide) j 63 [13, 14, -28, 20, -7, 13, -20, -14, -12, -39, -18, -22, 34, 42, 34, -27, 6, 20, 22] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 0) (by decide) (by decide) j 7 [-1, 0, 0, -1, 0, -1, 1, 0, 2, 3, 3, -1, -1, 0, -1, 1, -1, -1, 1] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 0) (by decide) (by decide) j 21 [-2, -7, -7, 5, -7, -2, -5, 7, -3, 6, 6, 5, -2, 0, -2, 9, 12, 5, -5] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 0) (by decide) (by decide) j 63 [2, 7, -77, -26, -35, 2, -37, -7, 3, -6, 36, 16, 44, 21, 44, -9, 30, 37, 47] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order39 (j : Fin 19) (hj : selected j) : Sep (board 19 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e
  · refine fromCert (m := 19) (b := 1) (by decide) (by decide) j 66 [19, -38, 29, -3, 13, -29, -19, -20, -39, -17, -28, 48, 57, 48, -32, 10, 29, 28, -13] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 1) (by decide) (by decide) j 22 [-1, 2, -5, -1, -3, 5, 1, 8, 9, 9, -2, -6, -3, -6, 4, -4, -5, 2, 3] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 1) (by decide) (by decide) j 11 [-4, -3, 2, -4, -1, -2, 4, -1, 3, 3, 3, -2, -1, -2, 5, 6, 2, -3, 1] ?_
    rw [e]
    decide
  · refine fromCert (m := 19) (b := 1) (by decide) (by decide) j 33 [4, -41, -13, -18, 1, -20, -4, 1, -3, 19, 8, 24, 12, 24, -5, 16, 20, 25, -1] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order40 (j : Fin 20) (hj : selected j) : Sep (board 20 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 20) (b := 0) (by decide) (by decide) j 69 [-57, 38, -76, 64, 15, 11, -64, -38, -52, -33, -10, -50, 102, 114, 102, -49, 26, 64, 50, -68] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 0) (by decide) (by decide) j 23 [3, -2, 4, -7, -2, -3, 7, 2, 10, 9, 9, -1, -9, -6, -9, 5, -5, -7, 1, 6] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 0) (by decide) (by decide) j 23 [2, -9, -5, 3, -9, -2, -3, 9, -1, 6, 6, 7, -6, -4, -6, 11, 12, 3, -7, 4] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 0) (by decide) (by decide) j 69 [-156, 58, -185, 65, 12, -5, -134, -58, -83, 15, 61, -40, 192, 174, 192, -53, 76, 134, 109, -151] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 0) (by decide) (by decide) j 23 [22, -7, 14, -13, -7, 1, 13, 7, 12, -3, -3, 8, -20, -21, -20, 6, -6, -13, -8, 21] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order41 (j : Fin 20) (hj : selected j) : Sep (board 20 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 20) (b := 1) (by decide) (by decide) j 3 [-19, -19, 16, 18, 17, -16, 19, -13, 6, 26, 16, -3, 0, -3, 2, 35, 16, -16, -17, -57] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 1) (by decide) (by decide) j 1 [1, 1, -1, -1, -1, 1, -1, 1, 0, -1, -1, 0, 0, 0, 0, -2, -1, 1, 1, 3] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 1) (by decide) (by decide) j 3 [1, 1, -1, -3, -2, 1, -1, 1, 0, -2, -1, 0, 0, 0, 1, -2, -1, 1, 2, 6] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 1) (by decide) (by decide) j 1 [-18, -17, 13, 16, 15, -14, 18, -11, 7, 25, 16, -4, -2, -4, 3, 32, 14, -15, -15, -52] ?_
    rw [e]
    decide
  · refine fromCert (m := 20) (b := 1) (by decide) (by decide) j 3 [23, 20, -17, -21, -19, 17, -23, 14, -9, -31, -20, 6, 3, 6, -4, -40, -17, 20, 19, 66] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order42 (j : Fin 21) (hj : selected j) : Sep (board 21 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 21) (b := 0) (by decide) (by decide) j 1 [-1, 2, 0, 0, -1, -1, 0, -2, 0, -1, -2, -2, 2, 2, 2, -1, -2, 0, 2, 0, 4] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 0) (by decide) (by decide) j 35 [6, -15, -3, -3, 7, 5, 3, 15, 9, 18, 29, 9, -18, -12, -18, 10, 12, -3, -9, 1, -33] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 0) (by decide) (by decide) j 35 [2, -5, -1, -1, -21, -10, 1, 5, 3, 6, -2, 3, -6, -4, -6, 15, 4, -1, -3, 12, 24] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 0) (by decide) (by decide) j 7 [-18, 24, -5, -5, -14, -15, -2, -24, 1, -5, -17, -20, 26, 22, 26, -9, -22, 2, 27, -3, 50] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 0) (by decide) (by decide) j 35 [37, -40, -1, -1, 14, 25, 1, 40, 3, 6, 33, 38, -41, -39, -41, 15, 39, -1, -38, 12, -81] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order43 (j : Fin 21) (hj : selected j) : Sep (board 21 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 21) (b := 1) (by decide) (by decide) j 141 [157, 52, 52, -64, -41, 18, -122, -51, -138, -213, -158, 104, 140, 104, -81, -210, -18, 123, 41, 261, 35] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 1) (by decide) (by decide) j 47 [-13, -7, -7, 5, 1, 3, 11, 15, 24, 35, 5, -14, -8, -14, 10, 12, -3, -3, -1, -27, -2] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 1) (by decide) (by decide) j 141 [-13, -7, -7, -89, -46, 3, 11, 15, 24, -12, 5, -14, -8, -14, 57, 12, -3, -3, 46, 114, -2] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 1) (by decide) (by decide) j 47 [54, 11, 11, -28, -15, 2, -24, -37, -31, -55, -28, 22, 26, 22, -9, -86, -2, 45, 15, 76, 30] ?_
    rw [e]
    decide
  · refine fromCert (m := 21) (b := 1) (by decide) (by decide) j 141 [-29, -59, -59, -25, -5, -15, -8, 66, 21, 60, 22, 23, -7, 23, -3, 81, 15, 15, 5, -6, -37] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order44 (j : Fin 22) (hj : selected j) : Sep (board 22 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 22) (b := 0) (by decide) (by decide) j 71 [-212, 267, -52, -52, -148, -171, -18, -302, 51, -74, -211, -266, 320, 284, 320, -131, -214, 18, 301, -41, 587, -35] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 0) (by decide) (by decide) j 71 [129, -134, 37, 37, 78, 93, 21, 163, -24, 39, 116, 121, -184, -142, -184, 70, 84, -21, -150, 36, -318, 29] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 0) (by decide) (by decide) j 71 [137, -128, 47, 47, 30, 74, 19, 161, -42, 15, 61, 123, -180, -142, -180, 87, 76, -19, -156, 63, -237, 33] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 0) (by decide) (by decide) j 71 [-102, 172, -21, -21, -98, -95, -10, -152, -19, -49, -133, -132, 162, 142, 162, -57, -182, 10, 183, -7, 334, 20] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 0) (by decide) (by decide) j 71 [67, -74, -5, -5, 24, 45, 1, 72, 9, 12, 63, 70, -73, -71, -73, 27, 75, -1, -68, 22, -147, -2] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order45 (j : Fin 22) (hj : selected j) : Sep (board 22 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 22) (b := 1) (by decide) (by decide) j 99 [11, -21, -21, -125, -66, 7, -71, 42, -36, -21, -85, 64, 78, 64, -5, -64, -7, 92, 13, 181, -7, 53] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 1) (by decide) (by decide) j 132 [44, 27, 27, 79, 33, 13, 19, -21, 18, -6, -7, -32, -6, -32, -14, -34, -13, -13, 10, -74, 20, -43] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 1) (by decide) (by decide) j 396 [220, 129, 129, -43, -33, 23, -7, -159, -90, -366, -53, -16, 30, -16, 26, -182, -23, -23, 170, 326, 76, -137] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 1) (by decide) (by decide) j 66 [44, -3, -3, -65, -33, 1, -29, -27, -24, -36, -31, 28, 30, 28, 4, -94, -1, 65, 16, 106, 32, 17] ?_
    rw [e]
    decide
  · refine fromCert (m := 22) (b := 1) (by decide) (by decide) j 396 [44, -93, -93, 31, 33, -35, -41, 87, -18, 6, 29, 76, 6, 76, -74, 122, 35, 35, 34, -14, -64, -67] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order46 (j : Fin 23) (hj : selected j) : Sep (board 23 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 23) (b := 0) (by decide) (by decide) j 559 [428, -461, -44, -44, -588, -123, 86, 106, 195, -106, 277, -66, -192, -20, -192, 229, -22, -86, 45, 175, 99, 21, 376] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 0) (by decide) (by decide) j 559 [-111, 322, 95, 95, 304, 75, 43, -51, -78, 51, -128, -137, 8, 94, 8, -126, -232, -43, 68, 16, -74, 69, -202] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 0) (by decide) (by decide) j 559 [97, 192, 199, 199, -34, 10, 43, 105, -234, -105, -427, 19, -148, -62, -148, 95, -180, -43, -140, 263, 251, 121, -176] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 0) (by decide) (by decide) j 559 [318, -16, 30, 30, -463, -94, 43, 131, -260, -131, -11, 45, -174, -88, -174, 225, -544, -43, 198, 211, 212, 316, 201] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 0) (by decide) (by decide) j 559 [59, -10, -121, -121, 60, 81, -43, 12, 117, -12, 63, 98, 31, -55, 31, -69, 219, 43, -16, 62, -147, -82, -84] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order47 (j : Fin 23) (hj : selected j) : Sep (board 23 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 23) (b := 1) (by decide) (by decide) j 409 [-763, -304, -304, 412, 191, 458, -182, 501, 182, 659, 186, 152, -216, 152, -373, 918, -30, -49, -143, -707, -993, -48, 428] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 1) (by decide) (by decide) j 409 [346, 140, 140, 4, -18, -71, 30, -150, -30, -212, -161, -70, 121, -70, 48, -412, -40, 71, 82, 148, 312, -64, -111] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 1) (by decide) (by decide) j 409 [44, 84, 84, 166, 71, 121, 18, -90, -18, -209, 67, -42, -91, -42, -53, 80, -24, -121, 131, 7, -140, -202, 97] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 1) (by decide) (by decide) j 409 [-328, -180, -180, 287, 140, 325, -97, 76, 97, 331, 207, 90, -214, 90, -237, 296, -7, 84, -47, -424, -518, -93, 318] ?_
    rw [e]
    decide
  · refine fromCert (m := 23) (b := 1) (by decide) (by decide) j 409 [-66, -126, -126, 160, 98, 23, -27, 135, 27, 109, 104, 63, -68, 63, -125, 289, 36, -23, 8, -215, -199, -106, 59] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order48 (j : Fin 24) (hj : selected j) : Sep (board 24 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 24) (b := 0) (by decide) (by decide) j 156 [167, -64, 29, 29, -292, -77, -36, 69, 0, -69, 8, -54, -98, 25, -98, 146, -148, -29, 25, 90, 146, 159, 154, -65] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 0) (by decide) (by decide) j 78 [-25, 32, 5, 5, 68, 19, 18, -15, 0, 15, -4, -12, 10, 7, 10, -34, -4, -5, 7, -6, -34, -21, -38, 13] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 0) (by decide) (by decide) j 26 [-5, -4, 1, 1, 24, 9, 14, -3, 0, 3, -6, 8, 2, -9, 2, -12, 20, -1, -9, 4, -12, -25, -18, 13] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 0) (by decide) (by decide) j 468 [485, 284, 215, 215, -976, -275, -240, 291, -468, -291, -328, -126, -350, 67, -350, 566, -1108, -59, 223, 366, 722, 969, 394, -299] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 0) (by decide) (by decide) j 52 [15, 12, -3, -3, -20, -1, -16, 9, 0, -9, -8, 2, -6, 1, -6, 10, -8, 3, 1, 14, 10, 23, 2, -13] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order49 (j : Fin 24) (hj : selected j) : Sep (board 24 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e
  · refine fromCert (m := 24) (b := 1) (by decide) (by decide) j 20 [86, 8, 8, -46, -27, -56, -4, 0, 4, 31, -84, -4, 76, -171, 23, -156, -8, 76, -27, 23, 136, 54, -64, 167] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 1) (by decide) (by decide) j 2 [-2, 0, 0, 2, 1, 2, 0, 0, 0, -1, 2, 0, -2, 5, -1, 4, 0, -2, 1, -1, -4, -2, 2, -5] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 1) (by decide) (by decide) j 2 [-2, 0, 0, 2, 1, 2, 0, 0, 0, -1, 2, 0, -2, 3, -1, 4, 0, -2, 1, -1, -4, -2, 2, -3] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 1) (by decide) (by decide) j 12 [62, 8, 8, -30, -17, -36, 0, -12, 0, 9, -48, -4, 44, -101, 17, -108, -4, 48, -13, 21, 92, 30, -40, 97] ?_
    rw [e]
    decide
  · refine fromCert (m := 24) (b := 1) (by decide) (by decide) j 4 [6, 0, 0, -2, -1, -4, 0, 0, 0, 1, -4, 0, 4, -9, 1, -8, 0, 4, -1, 1, 8, 2, -4, 9] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order50 (j : Fin 25) (hj : selected j) : Sep (board 25 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 144 [193, -230, 19, 19, -254, -40, 60, 87, 0, -87, -47, 90, -106, -109, 197, 127, 112, -19, -109, 153, 127, -63, 80, 41, -303] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 72 [-25, 38, 5, 5, 62, 16, 12, -15, 0, 15, -1, -18, 10, 13, -5, -31, -16, -5, 13, -9, -31, -9, -32, 7, 15] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 72 [-25, 38, 5, 5, 62, 16, 12, -15, 0, 15, -1, -18, 10, 13, -77, -31, -16, -5, 13, -9, -31, -9, -32, 7, 87] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 432 [595, -386, 169, 169, -842, -136, 132, 357, -432, -357, -509, 414, -382, -439, 767, 493, -80, -25, -295, 603, 637, 99, 128, 107, -1149] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 144 [55, -26, -11, -11, -50, 8, -12, 33, 0, -33, -41, 54, -22, -43, 83, 25, 64, 11, -43, 63, 25, -9, -16, -1, -105] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 0) (by decide) (by decide) j 36 [-5, 22, 1, 1, -2, -4, -12, -3, 0, 3, 7, -18, 2, 17, -37, 1, -32, -1, 17, -9, 1, 27, 8, -13, 39] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order51 (j : Fin 25) (hj : selected j) : Sep (board 25 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 398 [1171, 82, 82, 590, -518, -767, -427, 0, -152, -20, -861, 538, 972, -1994, -488, -1599, -468, 1165, -325, 284, 1008, 264, -77, 2532, -579] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 199 [-129, 10, 10, 4, 97, 154, 45, 0, 30, -17, 94, -80, -129, 315, 23, 203, 40, -154, 72, -77, -178, -94, 44, -395, 75] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 199 [-129, 10, 10, 4, 97, 154, 45, 0, 30, -17, 94, -80, -129, 116, 23, 203, 40, -154, 72, -77, -178, -94, 44, -196, 75] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 398 [1501, 186, 186, 552, -544, -837, -357, -398, -238, -356, -759, 502, 904, -1902, -408, -2035, -450, 1235, -213, 518, 1306, 162, -97, 2404, -595] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 398 [443, -22, -22, 230, -94, -299, -99, 0, -66, -82, -167, 176, 244, -494, -170, -367, -88, 299, -39, 50, 312, -32, -57, 670, -165] ?_
    rw [e]
    decide
  · refine fromCert (m := 25) (b := 1) (by decide) (by decide) j 199 [28, 4, 4, -78, -1, -18, 18, 0, 12, 33, -42, -32, 28, -73, 49, -78, 16, 18, -11, 9, 88, 42, -62, 41, 30] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order52 (j : Fin 26) (hj : selected j) : Sep (board 26 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 2354 [2207, -549, 363, 363, -1856, -1378, -677, 236, 0, -1265, -573, -501, -256, 481, -1291, 585, -1561, -1049, 824, 1172, 1957, 1071, 1384, 332, 1035, -1029] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 1177 [-323, 331, 77, 77, 806, 327, 346, -138, 0, 231, -34, -116, 30, 8, 326, -372, 45, -15, -23, -27, -496, -337, -530, 145, -296, 93] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 1177 [-323, 331, 77, 77, 806, 327, 346, -138, 0, 231, -34, -116, 30, 8, -851, -372, 45, -15, -23, -27, -496, -337, -530, 145, 881, 93] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 2354 [2191, 1457, 979, 979, -2042, -1544, -1119, 630, -2354, -1771, -2557, 69, -444, 117, -823, 1033, -4197, -955, 1282, 1812, 3339, 2869, 782, 208, 379, -1141] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 2354 [631, 483, -165, -165, -168, -74, -665, 204, 0, -495, -615, 325, 58, -63, 81, -13, 87, -29, 34, 654, 375, 447, -240, -112, -23, -291] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 0) (by decide) (by decide) j 1177 [30, 64, 22, 22, -534, 17, -54, 144, 0, 66, 189, -186, -236, 94, -289, 337, -354, 118, 24, -23, 57, 454, 246, -356, 53, 210] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order53 (j : Fin 26) (hj : selected j) : Sep (board 26 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 1738 [-1086, -2104, 103, -174, 1664, 3316, 298, 0, 778, 2774, 22, -24, 252, -190, -290, 1302, 1350, 629, -166, -3196, -1210, -422, -1900, 166, 1076, -2207] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 869 [344, 404, 81, 420, -151, -303, -120, 0, -80, -493, -143, -2, 21, 129, -169, -326, -322, -20, 131, 313, 44, -180, 421, -131, -200, 323] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 869 [344, 404, 81, 420, -151, -303, -120, 0, -80, -493, -143, -2, 21, -740, -169, -326, -322, -20, 131, 313, 44, -180, 421, 738, -200, 323] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 1738 [400, -1632, 559, -320, 1522, 2962, 588, -1738, 392, 1286, 440, -164, -16, 150, 46, -662, 1404, 967, 314, -2142, 132, -856, -1976, -314, 980, -2191] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 1738 [162, -800, -169, 218, 712, 600, 186, 0, 124, 460, 352, 90, -76, 278, -216, 766, 586, 31, 188, -1050, -242, -590, -696, -188, 310, -631] ?_
    rw [e]
    decide
  · refine fromCert (m := 26) (b := 1) (by decide) (by decide) j 869 [38, -16, 14, -378, 49, 12, 108, 0, 72, 183, -132, -172, 68, -203, 239, -228, 116, 18, -31, -21, 308, 162, -292, 31, 180, -30] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order54 (j : Fin 27) (hj : selected j) : Sep (board 27 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 4422 [1846, -1992, -2666, 449, -1798, 1196, 4114, 618, 0, 40, 3436, -388, -248, 758, -1348, 80, 532, 1028, 1577, 746, -2874, -812, 562, -2404, 1100, 658, -3115] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 737 [3, 293, 347, 69, 354, -133, -264, -102, 0, -71, -424, -122, -2, 18, 108, -142, -281, -277, -17, 113, 274, 41, -150, 361, -110, -173, 278] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 737 [3, 293, 347, 69, 354, -133, -264, -102, 0, -71, -424, -122, -2, 18, -629, -142, -281, -277, -17, 113, 274, 41, -150, 361, 627, -173, 278] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 1474 [246, 442, -1026, 499, -452, 886, 1936, 480, -1474, 74, 608, 314, -164, 2, 12, 148, -932, 870, 817, 422, -1116, 414, -508, -1352, -176, 554, -1525] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 4422 [464, 606, -1360, -383, 214, 1048, 440, 438, 0, -172, 260, 784, 182, -164, 490, -344, 1250, 886, 73, 772, -1350, -46, -1090, -1160, -308, 266, -977] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 0) (by decide) (by decide) j 2211 [-95, 57, -179, 26, -892, 281, 253, 282, 0, 283, 652, -313, -428, 167, -472, 566, -437, 419, 47, -139, -324, 667, 328, -868, 44, 565, -205] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order55 (j : Fin 27) (hj : selected j) : Sep (board 27 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 581 [2099, 106, 480, 372, 39, 963, 636, -923, -613, -1984, -1161, -76, -125, -1217, -303, -2338, 583, 915, 1628, 340, 168, -1644, -171, 1141, 23, -374, 923] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 1162 [508, 556, 117, 570, -212, -408, -150, -18, -124, -716, -214, -4, 24, 150, -230, -490, -428, -13, 208, 446, 70, -270, 572, -154, -274, 439, 18] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 1162 [508, 556, 117, 570, -212, -408, -150, -18, -124, -716, -214, -4, 24, -1012, -230, -490, -428, -13, 208, 446, 70, -270, 572, 1008, -274, 439, 18] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 581 [1118, -222, 365, 65, 302, 932, 411, -950, -218, -734, -320, -82, -89, -411, -67, -1330, 522, 605, 778, -153, 273, -887, -475, 329, 193, -587, 369] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 1162 [1346, -128, 111, 362, 216, 328, 394, -464, -356, -1156, -352, 26, -156, -394, -248, -882, 458, 375, 972, 6, 126, -1150, -232, 420, 38, -239, 464] ?_
    rw [e]
    decide
  · refine fromCert (m := 27) (b := 1) (by decide) (by decide) j 1162 [-456, -188, -73, -594, 172, 46, 34, 190, 276, 844, 64, -216, 134, -34, 362, 266, 128, -121, -388, -318, 294, 526, -486, -182, 310, -115, -190] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order56 (j : Fin 28) (hj : selected j) : Sep (board 28 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 7050 [2962, -3360, -4286, 683, -2914, 1916, 6526, 942, 72, 112, 5668, -532, -392, 1226, -2068, 152, 1036, 1604, 2459, 1070, -4638, -1316, 1030, -3844, 1676, 1054, -4969, -72] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 7050 [292, 240, 2824, 203, 2726, -1144, -2984, -1578, 1002, -8, -1412, 38, 28, 416, 2162, -1018, -74, -3136, -931, -580, 1842, 94, 430, 3296, -2134, -1586, 2621, -1002] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 7050 [292, 240, 2824, 203, 2726, -1144, -2984, -1578, 1002, -8, -1412, 38, 28, 416, -4888, -1018, -74, -3136, -931, -580, 1842, 94, 430, 3296, 4916, -1586, 2621, -1002] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 7050 [1514, -1170, -5542, 1801, -3008, 4402, 8672, 1524, -5766, 1214, 6296, 3046, -724, 322, 1504, 1144, -1108, 3538, 2923, -110, -6336, 1598, -40, -6668, -2228, 2738, -7343, -1284] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 14100 [2014, -3270, -5342, -2149, -658, 3602, 472, 174, 2034, 814, 6196, 4946, 676, -28, 3854, -406, 9292, 1838, -1327, -910, -5886, -752, 310, -4018, -3178, 988, -3193, -2034] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 0) (by decide) (by decide) j 282 [-20, 84, -8, 17, -94, 32, 46, 54, -30, 16, 4, -76, -56, 14, -94, 62, -134, 68, 29, 32, -18, 94, -14, -106, 38, 70, -25, 30] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order57 (j : Fin 28) (hj : selected j) : Sep (board 28 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 1987 [-71, -3094, 520, -4040, 1153, 3635, 2170, -1617, -47, 1800, -147, -576, 1469, 1767, 1523, 676, 3717, 621, 1270, -2100, 182, -300, -2777, -2343, 2123, -3614, 1617, -2962] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 3974 [308, 1220, 179, 902, -524, -1328, -514, 242, -20, -756, 22, -76, 456, 1682, -282, 34, -1124, -539, -136, 882, 162, 126, 1524, -1758, -534, 1041, -242, -584] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 3974 [308, 1220, 179, 902, -524, -1328, -514, 242, -20, -756, 22, -76, 456, -2292, -282, 34, -1124, -539, -136, 882, 162, 126, 1524, 2216, -534, 1041, -242, -584] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 1987 [118, -2526, 675, -2493, 1554, 3362, 1403, -2462, 302, 1878, 860, -442, 665, 1625, 1079, -116, 2666, 787, 464, -2191, 733, -313, -2745, -2067, 1705, -3201, 475, -1514] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 3974 [-326, -2788, -383, -2374, 1432, 1354, 1344, -540, 176, 1884, 1396, -126, 756, 2684, 892, 2880, 2738, -423, 402, -2198, 164, -314, -2284, -2810, 1520, -2405, 540, -2014] ?_
    rw [e]
    decide
  · refine fromCert (m := 28) (b := 1) (by decide) (by decide) j 3974 [888, 524, 129, -238, 244, 42, 118, 130, 252, -12, -1072, -632, -182, -2118, 374, -2018, -144, 433, 124, 14, 1138, 2, -922, 1486, 370, 395, -130, 1000] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order58 (j : Fin 29) (hj : selected j) : Sep (board 29 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [4540, -4861, 6026, -1070, 11980, -1757, -4795, -7390, 6693, 363, 1360, -217, 1744, -4101, -10363, -5967, -1164, -12673, 1241, -3530, 1440, -2758, 2800, 5413, 12107, -7027, 7096, -6693, 12058] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [-2543, 2879, -4911, 1120, -9188, 1509, 4562, 5450, -4822, -253, 100, 24, -1470, 3734, 8308, 4316, 1193, 9177, -588, 2857, -1812, 1795, -1712, -4117, -9778, 5197, -6031, 4822, -9422] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [-2543, 2879, -4911, 1120, -9188, 1509, 4562, 5450, -4822, -253, 100, 24, -1470, 3734, 5591, 4316, 1193, 9177, -588, 2857, -1812, 1795, -1712, -4117, -7061, 5197, -6031, 4822, -9422] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [5664, -5782, 9342, -1299, 18429, -2034, -7586, -11003, 7742, 946, 1194, 1156, 2554, -6713, -13721, -8567, -2764, -18506, 1565, -5936, 2383, -2749, 3577, 7737, 16275, -10057, 10641, -10459, 18026] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [6085, -6608, 11841, -2649, 21838, -3489, -12163, -12963, 11565, 693, -188, 933, 3307, -7672, -15293, -10179, -830, -21926, 236, -6784, 4276, -3918, 4088, 10783, 18600, -12270, 14490, -11565, 20213] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 0) (by decide) (by decide) j 2717 [-545, 1179, -873, 302, -2264, 567, 1201, 1324, -980, 121, 124, -731, -736, 609, 86, 1222, -1129, 2033, 249, 717, -508, 1139, -384, -1736, -822, 1445, -1175, 980, -1250] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order59 (j : Fin 29) (hj : selected j) : Sep (board 29 1) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [20673, -35578, 9890, -68980, 6061, 19435, 46030, -36189, -4539, 11360, -1639, -12352, 30493, 9139, 31651, -8708, 57009, 6507, 26730, -20820, 30134, -380, -29789, -26031, 23331, -45468, 36189, -67554, -4540] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [-10899, 13237, -3271, 27842, -1108, -2711, -20072, 15595, 2326, -2608, 493, 4770, -10819, 5789, -13486, 7235, -22876, -3178, -11139, 7281, -15789, -413, 11958, 1524, -7574, 16508, -15595, 26214, 2543] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [-10899, 13237, -3271, 27842, -1108, -2711, -20072, 15595, 2326, -2608, 493, 4770, -10819, -6050, -13486, 7235, -22876, -3178, -11139, 7281, -15789, -413, 11958, 13363, -7574, 16508, -15595, 26214, 2543] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [27022, -36438, 12495, -70881, 8250, 17258, 49655, -47798, -3514, 11982, 4172, -13762, 31085, 7949, 34595, -16580, 59378, 8191, 26672, -23419, 40609, -109, -32877, -27375, 23485, -48933, 35959, -71282, -5664] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [27304, -31283, 7962, -67264, 3182, 1054, 48369, -37200, -5184, 6464, 3136, -12331, 31391, 6134, 32917, -8490, 54883, 2502, 26882, -17683, 39424, 951, -24554, -24550, 18845, -39245, 37200, -72889, -6085] ?_
    rw [e]
    decide
  · refine fromCert (m := 29) (b := 1) (by decide) (by decide) j 11839 [113, 3619, -431, 4682, 824, 392, -3622, 3575, 1262, -112, -3102, -812, -3152, -6143, -1596, -4483, -4614, 953, -1931, 1039, -97, -163, -1157, 5876, -180, 4050, -3575, 8970, 545] ?_
    rw [e]
    decide

set_option maxHeartbeats 2000000 in
private lemma order60 (j : Fin 30) (hj : selected j) : Sep (board 30 0) j := by
  have cases_j : j.val = 0 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 14 ∨ j.val = 19 ∨ j.val = 24 ∨ j.val = 29 := by
    unfold selected at hj
    omega
  rcases cases_j with e | e | e | e | e | e | e
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [38218, 26135, -64674, 23072, -122896, 4869, 22675, 87094, -61041, -11667, 48296, -7143, -25384, 64385, -57593, 52433, -38044, 78233, 31553, 56986, -55410, 74526, 22338, -51057, 17483, 16523, -87746, 61041, -117614, -14726] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [-6006, -43701, 49735, -12511, 107306, -1570, -1787, -80132, 60871, 10180, -11848, 2341, 18630, -41311, 46445, -52294, 36341, -84322, -16114, -44865, 29457, -68919, -5957, 45684, -16032, -22820, 62246, -60871, 99210, 11783] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [-17845, -18653, 12729, -3802, 34784, 6639, 22348, -33314, 21760, 6517, -8596, 1926, 6690, -12368, 17665, -17792, 34165, -17157, -15456, -19663, 13242, -43693, -13486, 13741, -1909, 9467, 16531, -21760, 27338, 9066] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [41557, 51930, -58688, 34098, -112281, 13883, 4601, 92651, -110093, -5329, 50598, 23049, -29314, 59286, -72916, 57939, -78172, 71551, 40083, 49578, -64288, 121625, 25864, -58030, 23825, 8214, -92786, 48820, -116638, -19777] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [30284, 77240, -67245, 18930, -162616, -4530, -56282, 130575, -92484, -17460, 25136, 17292, -33277, 88429, -51370, 82107, -38374, 112241, 11266, 74662, -50041, 139512, 24181, -45370, -6450, 14943, -86175, 92484, -193391, -24543] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [-4979, 11119, 3167, 1432, -6268, 7717, 12179, 944, 2054, 4991, 788, -16229, -9224, -4141, -18128, 6250, -24117, 4367, 5209, 605, -1442, 10107, -4010, -19422, 10582, 12647, 1735, -2054, 16198, 1678] ?_
    rw [e]
    decide
  · refine fromCert (m := 30) (b := 0) (by decide) (by decide) j 61273 [-11839, 25048, -37006, 8709, -72522, 8209, 24135, 46818, -39111, -3663, 3252, -415, -11940, 28943, 32493, 34502, -2176, 67165, 658, 25202, -16215, 25226, -7529, -31943, -47150, 32287, -45715, 39111, -71872, -2717] ?_
    rw [e]
    decide


private lemma small (m b : ℕ) (hb : b ≤ 1) (lo : 28 < 2*m+b) (hi : 2*m+b ≤ 60) :
    ∀ j : Fin m, selected j → Sep (board m b) j := by
  interval_cases b
  · have lower : 15 ≤ m := by omega
    have upper : m ≤ 30 := by omega
    interval_cases m
    · exact order30
    · exact order32
    · exact order34
    · exact order36
    · exact order38
    · exact order40
    · exact order42
    · exact order44
    · exact order46
    · exact order48
    · exact order50
    · exact order52
    · exact order54
    · exact order56
    · exact order58
    · exact order60
  · have lower : 14 ≤ m := by omega
    have upper : m ≤ 29 := by omega
    interval_cases m
    · exact order29
    · exact order31
    · exact order33
    · exact order35
    · exact order37
    · exact order39
    · exact order41
    · exact order43
    · exact order45
    · exact order47
    · exact order49
    · exact order51
    · exact order53
    · exact order55
    · exact order57
    · exact order59

private theorem parent_iff_children :
    OMA.R_OeisA71524_conjecture1_R3.H3 ↔ (H1 ∧ H2) := by
  rw [splitKernel]
  constructor
  · intro h
    constructor
    · intro m b hb hn
      dsimp only
      intro j hj
      exact h m b hb (by omega) j (.inl hj)
    · intro m b hb hn
      dsimp only
      intro j hj
      obtain ⟨r, d, hd, hr⟩ := h m b hb (by omega) j (.inr hj)
      exact ⟨r, d, hd, fun k _ => hr k⟩
  · rintro ⟨ha, hr⟩ m b hb hn
    rcases le_or_gt (2*m+b) 60 with hs | ht
    · exact small m b hb hn hs
    · exact tail ha hr m b hb ht

end Helpers

theorem main : H1 → H2 → OMA.R_OeisA71524_conjecture1_R3.H3 := by
  intro ha hr
  exact parent_iff_children.mpr ⟨ha, hr⟩

end OMA.R_OeisA71524_conjecture1_R3_H3_R1
