import OMAReductions.R_oeis_a352813_R2_H2_R1_H4_R1

/-!
The finite slice n = 40 of the reduction R2.H2.R1.H4.R1 of oeis-a352813: the product of an optimal
subset of {1, ..., 2n} is also the product of a subset with exactly n elements.

-- Credit: @Pampasgras
-- Source: OEIS A352813 and A038667 (the conjecture was checked there for n <= 70 by M. Alekseyev).

The file gives a subset `W` with n elements and product P, where P * Q = (2n)! and P <= Q.  An optimal
subset has a product p with P <= p <= Q, and p divides (2n)!.  So it is enough that no subset product
lies strictly between P and Q.  The kernel checks this for all divisors of (2n)!.

The prime 2 is left out of the search.  Write (2n)! = 2^E * A * B * C with A, B, C odd.  An odd
divisor d is stored as its representative, the number d * 2^s in a fixed octave [T, 2T).  `buildD`
lists the representatives for A and for B in descending order: scaling by a prime q rotates such a
list (`rotD`) and `mergeD` merges two lists.  If a * a' = A, then the representatives of a and a'
have the fixed product PI (`rep_pair`), so a product p = 2^j * c * a * b in the window gives a
representative u for A and one, z, for c * b with V * u < PI * z < V2 * u, where V = P * 2^v and
V2 = Q * 2^v (`partner`).  For a divisor c of C and a power of two f, z = c * x / f for a member x of
the list for B taken over two octaves (`twoOct`, `mem_twoOct_of`), and multiplication by c / f keeps
the order.  So one kernel check (`checkP`) builds the two lists once and runs, for each of several
divisors c, a two-pointer scan (`scanD`) with PI * c, V * f and V2 * f.  By the symmetry
p -> (2n)! / p only u with u^2 >= PI are needed.  A few pairs exist that do not come from subset
products; for these a complete search (`subsetProd`) shows that.
-/

namespace OctaveSplit

/-- Lists of naturals, monomorphic to keep the kernel terms small. -/
inductive NatList where
  | nil : NatList
  | cons : ℕ → NatList → NatList

namespace NatList

def toL : NatList → List ℕ
  | nil => []
  | cons x xs => x :: toL xs

/-- The merge of two descending lists. -/
noncomputable def mergeD (l : NatList) : NatList → NatList :=
  NatList.rec (fun m => m) (fun x xs ih m => NatList.rec (cons x xs)
    (fun y ys ih2 => Bool.rec (cons y ih2) (cons x (ih (cons y ys))) (Nat.ble y x)) m) l

/-- The scaled values `q * y / R` that stay below T2, followed by `tail`. -/
noncomputable def passN (q R T2 : ℕ) (tail : NatList) (m : NatList) : NatList :=
  NatList.rec tail (fun y _ ih => Bool.rec (cons (Nat.div (Nat.mul q y) R) ih) ih
    (Nat.ble T2 (Nat.div (Nat.mul q y) R))) m

/-- The halves of the scaled values `q * y / R`, as long as these reach T2 (on a descending list
these are the first ones). -/
noncomputable def passW (q R T2 : ℕ) (m : NatList) : NatList :=
  NatList.rec nil (fun y _ ih => Bool.rec nil (cons (Nat.div (Nat.div (Nat.mul q y) R) 2) ih)
    (Nat.ble T2 (Nat.div (Nat.mul q y) R))) m

/-- Multiplication by q modulo powers of two, on a descending list in one octave. -/
noncomputable def rotD (q R T2 : ℕ) (m : NatList) : NatList := passN q R T2 (passW q R T2 m) m

noncomputable def powD (T2 q R e : ℕ) (l : NatList) : NatList :=
  Nat.rec l (fun _ ih => mergeD l (rotD q R T2 ih)) e

/-- The representatives in one octave of all d * x, with x in `l` and d a divisor of the product of
the prime powers in `F`. -/
noncomputable def buildD (T2 : ℕ) (F : List (ℕ × ℕ × ℕ)) : NatList → NatList :=
  List.rec (fun l => l) (fun t _ ih l => ih (powD T2 t.1 t.2.1 t.2.2 l)) F

noncomputable def isEx (ex : List ℕ) (u m : ℕ) : Bool :=
  List.rec false (fun e _ ih => Bool.rec ih true (Nat.beq (Nat.mul e u) m)) ex

noncomputable def flagged (ex : List ℕ) (PI V u b : ℕ) (bs : NatList) (r : Bool) : Bool :=
  Bool.rec false (NatList.rec r (fun b1 _ _ => Bool.rec false r (Nat.ble (Nat.mul PI b1) (Nat.mul V u)))
    bs) (isEx ex u (Nat.mul PI b))

/-- Two pointers through two descending lists (`la` is used down to XU): no PI * b lies strictly
between V * u and V2 * u, except for the members e of `ex` with e * u = PI * b. -/
noncomputable def scanD (PI V V2 XU : ℕ) (ex : List ℕ) (la : NatList) : NatList → Bool :=
  NatList.rec (fun _ => true) (fun u _ ihu lb => Bool.rec true (NatList.rec true
    (fun b bs ihb => Bool.rec (Bool.rec (flagged ex PI V u b bs (ihu (cons b bs))) (ihu (cons b bs))
        (Nat.ble (Nat.mul PI b) (Nat.mul V u))) ihb (Nat.ble (Nat.mul V2 u) (Nat.mul PI b))) lb)
    (Nat.ble XU u)) la

/-- The halves of all members. -/
noncomputable def halves (l : NatList) : NatList := NatList.rec nil (fun y _ ih => cons (Nat.div y 2) ih) l

/-- A list in the octave [T, 2T) followed by its halves: the same numbers in [T / 2, 2T). -/
noncomputable def twoOct (l : NatList) : NatList := NatList.rec (halves l) (fun y _ ih => cons y ih) l

/-- Drops the first members x with c * x >= lim (on a descending list: all of them). -/
noncomputable def dropGe (c lim : ℕ) (l : NatList) : NatList :=
  NatList.rec nil (fun x xs ih => Bool.rec (cons x xs) ih (Nat.ble lim (Nat.mul c x))) l

/-- One kernel check: the lists for A (octave TA) and B (octave T, two octaves) are built once, then
each piece (c, f, ex) is scanned with PI * c, V * f and V2 * f. -/
noncomputable def checkP (PI V V2 XU T2A T2B T2C : ℕ) (FA FB : List (ℕ × ℕ × ℕ)) (uA uB : ℕ)
    (cs : List (ℕ × ℕ × List ℕ)) : Bool :=
  (fun la lb => List.rec true (fun t _ ih => Bool.rec false ih
    (scanD (Nat.mul PI t.1) (Nat.mul V t.2.1) (Nat.mul V2 t.2.1) XU t.2.2 la
      (dropGe t.1 (Nat.mul T2B t.2.1) lb))) cs)
    (buildD T2A FA (cons uA nil)) (twoOct (buildD T2C FB (cons uB nil)))

lemma le_of_ble {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.ble_eq.mp h

lemma lt_of_ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  by_contra h1
  rw [Nat.ble_eq.mpr (by omega : x ≤ y)] at h
  exact absurd h (by simp)

/-! ### Merging -/

lemma mergeD_cons (x y : ℕ) (xs ys : NatList) :
    mergeD (cons x xs) (cons y ys) = if y ≤ x then cons x (mergeD xs (cons y ys))
      else cons y (mergeD (cons x xs) ys) := by
  have h : mergeD (cons x xs) (cons y ys) =
      Bool.rec (cons y (mergeD (cons x xs) ys)) (cons x (mergeD xs (cons y ys))) (Nat.ble y x) := rfl
  rw [h]
  cases h1 : Nat.ble y x with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma mem_mergeD (z : ℕ) (l m : NatList) : z ∈ toL (mergeD l m) ↔ z ∈ toL l ∨ z ∈ toL m := by
  induction l generalizing m with
  | nil =>
    have h : mergeD nil m = m := rfl
    rw [h]
    simp [toL]
  | cons x xs ihx =>
    induction m with
    | nil =>
      have h : mergeD (cons x xs) nil = cons x xs := rfl
      rw [h]
      simp [toL]
    | cons y ys ihy =>
      rw [mergeD_cons]
      split_ifs
      · simp only [toL, List.mem_cons, ihx, or_assoc]
      · simp only [toL, List.mem_cons, ihy]
        tauto

def SortedD (l : NatList) : Prop := (toL l).Pairwise fun x y => y ≤ x

lemma sorted_mergeD {l m : NatList} (hl : SortedD l) (hm : SortedD m) : SortedD (mergeD l m) := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ihx =>
    have hl' := List.pairwise_cons.mp hl
    induction m with
    | nil => exact hl
    | cons y ys ihy =>
      have hm' := List.pairwise_cons.mp hm
      rw [mergeD_cons]
      split_ifs with h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihx hl'.2 hm⟩
        rcases (mem_mergeD z xs _).mp hz with hz | hz
        · exact hl'.1 z hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact h
          · exact (hm'.1 z hz).trans h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hm'.2⟩
        rcases (mem_mergeD z _ ys).mp hz with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have := hl'.1 z hz
            omega
        · exact hm'.1 z hz

/-! ### Scaling inside one octave -/

lemma passN_cons (q R T2 y : ℕ) (tail ys : NatList) :
    passN q R T2 tail (cons y ys) = if T2 ≤ q * y / R then passN q R T2 tail ys
      else cons (q * y / R) (passN q R T2 tail ys) := by
  have h : passN q R T2 tail (cons y ys) = Bool.rec (cons (q * y / R) (passN q R T2 tail ys))
      (passN q R T2 tail ys) (Nat.ble T2 (q * y / R)) := rfl
  rw [h]
  cases h1 : Nat.ble T2 (q * y / R) with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma passW_cons (q R T2 y : ℕ) (ys : NatList) :
    passW q R T2 (cons y ys) = if T2 ≤ q * y / R
      then cons (q * y / R / 2) (passW q R T2 ys) else nil := by
  have h : passW q R T2 (cons y ys) = Bool.rec nil
      (cons (q * y / R / 2) (passW q R T2 ys)) (Nat.ble T2 (q * y / R)) := rfl
  rw [h]
  cases h1 : Nat.ble T2 (q * y / R) with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma mem_passN (q R T2 z : ℕ) (tail m : NatList) : z ∈ toL (passN q R T2 tail m) ↔
    (∃ y ∈ toL m, q * y / R < T2 ∧ q * y / R = z) ∨ z ∈ toL tail := by
  induction m with
  | nil =>
    have h : passN q R T2 tail nil = tail := rfl
    rw [h]
    simp [toL]
  | cons y ys ih =>
    rw [passN_cons]
    split_ifs with h
    · rw [ih]
      simp only [toL, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · omega
        · exact Or.inl h1
        · exact Or.inr h1
    · simp only [toL, List.mem_cons, ih, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl ⟨by omega, h1.symm⟩)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1.2.symm
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)

lemma mem_passW (q R T2 z : ℕ) (m : NatList) (hz : z ∈ toL (passW q R T2 m)) :
    ∃ y ∈ toL m, T2 ≤ q * y / R ∧ q * y / R / 2 = z := by
  induction m with
  | nil => simp [passW, toL] at hz
  | cons y ys ih =>
    rw [passW_cons] at hz
    split_ifs at hz with h
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, List.mem_cons_self, h, rfl⟩
      · obtain ⟨w, hw, h1⟩ := ih hz
        exact ⟨w, List.mem_cons_of_mem _ hw, h1⟩
    · simp [toL] at hz

lemma scale_mono (q R : ℕ) {x y : ℕ} (h : y ≤ x) : q * y / R ≤ q * x / R :=
  Nat.div_le_div_right (Nat.mul_le_mul_left q h)

lemma passW_mem (q R T2 : ℕ) {m : NatList} (hm : SortedD m) {y : ℕ} (hy : y ∈ toL m)
    (h : T2 ≤ q * y / R) : q * y / R / 2 ∈ toL (passW q R T2 m) := by
  induction m with
  | nil => simp [toL] at hy
  | cons y0 ys ih =>
    have hm' := List.pairwise_cons.mp hm
    rw [passW_cons]
    have h0 : T2 ≤ q * y0 / R := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact h.trans (scale_mono q R (hm'.1 y hy))
    rw [if_pos h0]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hm'.2 hy)

lemma sorted_passN (q R T2 : ℕ) {tail m : NatList} (ht : SortedD tail) (hm : SortedD m)
    (hc : ∀ z ∈ toL tail, ∀ y ∈ toL m, z ≤ q * y / R) : SortedD (passN q R T2 tail m) := by
  induction m with
  | nil => exact ht
  | cons y ys ih =>
    have hm' := List.pairwise_cons.mp hm
    have h1 := ih hm'.2 (fun z hz w hw => hc z hz w (List.mem_cons_of_mem _ hw))
    rw [passN_cons]
    split_ifs with h
    · exact h1
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h1⟩
      rcases (mem_passN q R T2 z tail ys).mp hz with ⟨w, hw, -, rfl⟩ | hz
      · exact scale_mono q R (hm'.1 w hw)
      · exact hc z hz y List.mem_cons_self

lemma sorted_passW (q R T2 : ℕ) {m : NatList} (hm : SortedD m) : SortedD (passW q R T2 m) := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    have hm' := List.pairwise_cons.mp hm
    rw [passW_cons]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hm'.2⟩
      obtain ⟨w, hw, -, rfl⟩ := mem_passW q R T2 z ys hz
      exact Nat.div_le_div_right (scale_mono q R (hm'.1 w hw))
    · exact List.Pairwise.nil

/-- All members lie in the octave [T, 2T). -/
def InOct (T : ℕ) (l : NatList) : Prop := ∀ y ∈ toL l, T ≤ y ∧ y < 2 * T

/-- `R` is the power of two with R ≤ q < 2R. -/
def Lead (q R : ℕ) : Prop := R ≤ q ∧ q < 2 * R ∧ ∃ r, R = 2 ^ r

lemma le_scale {q R : ℕ} (h : Lead q R) (y : ℕ) : y ≤ q * y / R := by
  have hR : 0 < R := by have := h.2.1; have := h.1; omega
  rw [Nat.le_div_iff_mul_le hR, mul_comm y R]
  exact Nat.mul_le_mul_right y h.1

lemma scale_lt {q R : ℕ} (h : Lead q R) {y : ℕ} (hy : 0 < y) : q * y / R < 2 * y := by
  have hR : 0 < R := by have := h.2.1; have := h.1; omega
  rw [Nat.div_lt_iff_lt_mul hR]
  calc q * y < 2 * R * y := Nat.mul_lt_mul_of_pos_right h.2.1 hy
    _ = 2 * y * R := by ring

lemma inOct_rotD {q R T : ℕ} (h : Lead q R) {m : NatList} (hm : InOct T m) :
    InOct T (rotD q R (2 * T) m) := by
  intro z hz
  rcases (mem_passN q R (2 * T) z _ m).mp hz with ⟨y, hy, h1, rfl⟩ | hz
  · exact ⟨(hm y hy).1.trans (le_scale h y), h1⟩
  · obtain ⟨y, hy, h1, rfl⟩ := mem_passW q R (2 * T) z m hz
    have h2 := hm y hy
    have h3 := scale_lt h (by omega : 0 < y)
    omega

lemma sorted_rotD {q R T : ℕ} {m : NatList} (hm : InOct T m) (hs : SortedD m) :
    SortedD (rotD q R (2 * T) m) := by
  refine sorted_passN q R _ (sorted_passW q R _ hs) hs fun z hz y hy => ?_
  obtain ⟨w, hw, h1, rfl⟩ := mem_passW q R (2 * T) z m hz
  have h2 := (hm w hw).2
  have h3 := (hm y hy).1
  have h4 : q * w ≤ 2 * (q * y) := by
    calc q * w ≤ q * (2 * y) := Nat.mul_le_mul_left q (by omega)
      _ = 2 * (q * y) := by ring
  rw [Nat.div_div_eq_div_mul, mul_comm R 2, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

lemma powD_succ (T2 q R e : ℕ) (l : NatList) :
    powD T2 q R (e + 1) l = mergeD l (rotD q R T2 (powD T2 q R e l)) := rfl

lemma inv_powD {q R T : ℕ} (h : Lead q R) (e : ℕ) {l : NatList} (hl : InOct T l)
    (hs : SortedD l) : InOct T (powD (2 * T) q R e l) ∧ SortedD (powD (2 * T) q R e l) := by
  induction e with
  | zero => exact ⟨hl, hs⟩
  | succ e ih =>
    rw [powD_succ]
    refine ⟨fun z hz => ?_, sorted_mergeD hs (sorted_rotD ih.1 ih.2)⟩
    rcases (mem_mergeD z _ _).mp hz with hz | hz
    · exact hl z hz
    · exact inOct_rotD h ih.1 z hz

lemma inv_buildD {T : ℕ} (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, Lead t.1 t.2.1) {l : NatList}
    (hl : InOct T l) (hs : SortedD l) : InOct T (buildD (2 * T) F l) ∧ SortedD (buildD (2 * T) F l) := by
  induction F generalizing l with
  | nil => exact ⟨hl, hs⟩
  | cons t F ih =>
    have h := inv_powD (hF t List.mem_cons_self) t.2.2 hl hs
    exact ih (fun s hs => hF s (List.mem_cons_of_mem _ hs)) h.1 h.2

/-! ### Representatives -/

/-- `y` represents `d` in the octave [T, 2T): it is d times a power of two. -/
def Rep (T d y : ℕ) : Prop := (T ≤ y ∧ y < 2 * T) ∧ ∃ s, y = d * 2 ^ s

lemma rep_unique {T d y z : ℕ} (hy : Rep T d y) (hz : Rep T d z) : y = z := by
  obtain ⟨⟨h1, h2⟩, s, rfl⟩ := hy
  obtain ⟨⟨h3, h4⟩, t, rfl⟩ := hz
  have key : ∀ i j : ℕ, i < j → 2 * (d * 2 ^ i) ≤ d * 2 ^ j := by
    intro i j hij
    calc 2 * (d * 2 ^ i) = d * 2 ^ (i + 1) := by ring
      _ ≤ d * 2 ^ j := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by norm_num) hij)
  rcases lt_trichotomy s t with h | h | h
  · have := key s t h
    omega
  · rw [h]
  · have := key t s h
    omega

lemma rep_rotD {q R T d y : ℕ} (h : Lead q R) {m : NatList} (hms : SortedD m) (hy : y ∈ toL m)
    (hr : Rep T d y) (hT : 2 * (d * q) ≤ T) : ∃ z ∈ toL (rotD q R (2 * T) m), Rep T (q * d) z := by
  obtain ⟨⟨h1, h2⟩, s, hs⟩ := hr
  have h3 := le_scale h y
  have h4 := scale_lt h (y := y) (by omega)
  obtain ⟨hR1, hR2, r, hR⟩ := h
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, zero_mul] at hs
      omega
    · exact h0
  have h5 : 2 ^ (r + 1) ≤ 2 ^ s := by
    have h6 : d * (2 * q) ≤ d * 2 ^ s := by
      calc d * (2 * q) = 2 * (d * q) := by ring
        _ ≤ d * 2 ^ s := by omega
    have h7 := Nat.le_of_mul_le_mul_left h6 hd
    rw [pow_succ, ← hR]
    omega
  have h6 : r + 1 ≤ s := (Nat.pow_le_pow_iff_right (by norm_num)).mp h5
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
  have h7 : q * y / R = q * d * 2 ^ k * 2 := by
    rw [hs, hR]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    ring
  by_cases h8 : 2 * T ≤ q * y / R
  · refine ⟨q * y / R / 2, (mem_passN _ _ _ _ _ _).mpr (Or.inr (passW_mem _ _ _ hms hy h8)),
      ⟨by omega, by omega⟩, k, ?_⟩
    rw [h7]
    omega
  · refine ⟨q * y / R, (mem_passN _ _ _ _ _ _).mpr (Or.inl ⟨y, hy, by omega, rfl⟩),
      ⟨by omega, by omega⟩, k + 1, ?_⟩
    rw [h7]
    ring

lemma rep_powD {q R T d x : ℕ} (h : Lead q R) (e j : ℕ) {l : NatList} (hl : InOct T l)
    (hls : SortedD l) (hx : x ∈ toL l) (hr : Rep T d x) (hT : 2 * (d * q ^ e) ≤ T) (hj : j ≤ e) :
    ∃ z ∈ toL (powD (2 * T) q R e l), Rep T (q ^ j * d) z := by
  have hq : 0 < q := by have := h.2.1; have := h.1; omega
  induction e generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨x, hx, by rwa [pow_zero, one_mul]⟩
  | succ e ih =>
    rw [powD_succ]
    rcases j with _ | j
    · exact ⟨x, (mem_mergeD _ _ _).mpr (Or.inl hx), by rwa [pow_zero, one_mul]⟩
    · have h1 : d * q ^ e ≤ d * q ^ (e + 1) :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_right hq (by omega))
      obtain ⟨y, hy, hyr⟩ := ih j (by omega) (by omega)
      have h2 : q ^ j * d * q ≤ d * q ^ (e + 1) := by
        calc q ^ j * d * q = d * q ^ (j + 1) := by ring
          _ ≤ d * q ^ (e + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right hq hj)
      obtain ⟨z, hz, hzr⟩ := rep_rotD h (inv_powD h e hl hls).2 hy hyr (by omega)
      refine ⟨z, (mem_mergeD _ _ _).mpr (Or.inr hz), ?_⟩
      have h3 : q ^ (j + 1) * d = q * (q ^ j * d) := by ring
      rwa [h3]

/-- The product of the prime powers in `F`. -/
def value (F : List (ℕ × ℕ × ℕ)) : ℕ := (F.map fun t => t.1 ^ t.2.2).prod

lemma value_pos (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime) : 0 < value F := by
  apply List.prod_pos
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact pow_pos (hF t ht).pos _

lemma rep_buildD {T : ℕ} (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime ∧ Lead t.1 t.2.1)
    (d d0 x : ℕ) (l : NatList) (hl : InOct T l) (hls : SortedD l) (hd : d ∣ value F)
    (hx : x ∈ toL l) (hr : Rep T d0 x) (hT : 2 * (d0 * value F) ≤ T) :
    ∃ z ∈ toL (buildD (2 * T) F l), Rep T (d * d0) z := by
  induction F generalizing d d0 x l with
  | nil =>
    obtain rfl : d = 1 := by simpa [value] using hd
    exact ⟨x, hx, by rwa [one_mul]⟩
  | cons t F ih =>
    have hF' : ∀ s ∈ F, s.1.Prime ∧ Lead s.1 s.2.1 := fun s hs => hF s (List.mem_cons_of_mem _ hs)
    have ht := hF t List.mem_cons_self
    have hv : value (t :: F) = t.1 ^ t.2.2 * value F := by simp [value]
    rw [hv] at hd hT
    have hv0 : 0 < value F := value_pos F fun s hs => (hF' s hs).1
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow ht.1).mp h1
    have h3 : d0 * t.1 ^ t.2.2 ≤ d0 * (t.1 ^ t.2.2 * value F) :=
      Nat.mul_le_mul_left d0 (Nat.le_mul_of_pos_right _ hv0)
    obtain ⟨y, hy, hyr⟩ := rep_powD ht.2 t.2.2 j hl hls hx hr (by omega) hj
    have h4 : t.1 ^ j * d0 * value F ≤ d0 * (t.1 ^ t.2.2 * value F) := by
      calc t.1 ^ j * d0 * value F = t.1 ^ j * (d0 * value F) := by ring
        _ ≤ t.1 ^ t.2.2 * (d0 * value F) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht.1.pos hj)
        _ = d0 * (t.1 ^ t.2.2 * value F) := by ring
    have hinv := inv_powD ht.2 t.2.2 hl hls
    obtain ⟨z, hz, hzr⟩ := ih hF' d2 (t.1 ^ j * d0) y (powD (2 * T) t.1 t.2.1 t.2.2 l) hinv.1
      hinv.2 h2 hy hyr (by omega)
    refine ⟨z, hz, ?_⟩
    have h5 : t.1 ^ j * d2 * d0 = d2 * (t.1 ^ j * d0) := by ring
    rwa [h5]

/-! ### The scan -/

lemma isEx_sound (ex : List ℕ) (u m : ℕ) (h : isEx ex u m = true) : ∃ e ∈ ex, e * u = m := by
  induction ex with
  | nil => simp [isEx] at h
  | cons e ex ih =>
    have h1 : isEx (e :: ex) u m = Bool.rec (motive := fun _ => Bool) (isEx ex u m) true
        (Nat.beq (e * u) m) := rfl
    rw [h1] at h
    cases h2 : Nat.beq (e * u) m with
    | true => exact ⟨e, List.mem_cons_self, Nat.eq_of_beq_eq_true h2⟩
    | false =>
      rw [h2] at h
      obtain ⟨e', h3, h4⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ h3, h4⟩

lemma brec_true {b : Bool} {t e : Bool} (h : Bool.rec (motive := fun _ => Bool) e t b = true) :
    (b = true ∧ t = true) ∨ (b = false ∧ e = true) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

lemma flagged_true {ex : List ℕ} {PI V u b : ℕ} {bs : NatList} {r : Bool}
    (h : flagged ex PI V u b bs r = true) :
    isEx ex u (PI * b) = true ∧ r = true ∧ ∀ b1 bs1, bs = cons b1 bs1 → PI * b1 ≤ V * u := by
  have h0 : flagged ex PI V u b bs r = Bool.rec (motive := fun _ => Bool) false
      (NatList.rec (motive := fun _ => Bool) r (fun b1 _ _ => Bool.rec (motive := fun _ => Bool) false r
        (Nat.ble (PI * b1) (V * u))) bs) (isEx ex u (PI * b)) := rfl
  rw [h0] at h
  rcases brec_true h with ⟨h1, h2⟩ | ⟨-, h2⟩
  · refine ⟨h1, ?_, ?_⟩
    · cases bs with
      | nil => exact h2
      | cons b1 bs1 =>
        rcases brec_true h2 with ⟨-, h3⟩ | ⟨-, h3⟩
        · exact h3
        · exact absurd h3 (by simp)
    · intro b1 bs1 hb
      subst hb
      rcases brec_true h2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact le_of_ble h3
      · exact absurd h3 (by simp)
  · exact absurd h2 (by simp)

lemma scanD_cons (PI V V2 XU u b : ℕ) (ex : List ℕ) (as bs : NatList) (hu : XU ≤ u) :
    scanD PI V V2 XU ex (cons u as) (cons b bs) =
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
          (flagged ex PI V u b bs (scanD PI V V2 XU ex as (cons b bs)))
          (scanD PI V V2 XU ex as (cons b bs)) (Nat.ble (PI * b) (V * u)))
        (scanD PI V V2 XU ex (cons u as) bs) (Nat.ble (V2 * u) (PI * b)) := by
  have h0 : Nat.ble XU u = true := Nat.ble_eq.mpr hu
  let g : NatList → Bool := fun lb => NatList.rec (motive := fun _ => Bool) true
    (fun b bs ihb => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
        (flagged ex PI V u b bs (scanD PI V V2 XU ex as (cons b bs)))
        (scanD PI V V2 XU ex as (cons b bs)) (Nat.ble (Nat.mul PI b) (Nat.mul V u))) ihb
      (Nat.ble (Nat.mul V2 u) (Nat.mul PI b))) lb
  have h1 : ∀ lb, scanD PI V V2 XU ex (cons u as) lb = g lb := by
    intro lb
    have h2 : scanD PI V V2 XU ex (cons u as) lb = Bool.rec (motive := fun _ => Bool) true (g lb)
        (Nat.ble XU u) := rfl
    rw [h2, h0]
  rw [h1, h1]
  rfl

lemma scanD_sound (PI V V2 XU : ℕ) (ex : List ℕ) (la lb : NatList) (ha : SortedD la)
    (hb : SortedD lb) (h : scanD PI V V2 XU ex la lb = true) (u : ℕ) (hua : u ∈ toL la)
    (huX : XU ≤ u) (b : ℕ) (hbb : b ∈ toL lb) :
    PI * b ≤ V * u ∨ V2 * u ≤ PI * b ∨ ∃ e ∈ ex, e * u = PI * b := by
  induction la generalizing lb u b with
  | nil => simp [toL] at hua
  | cons u0 as iha =>
    have ha' := List.pairwise_cons.mp ha
    have hle : u ≤ u0 := by
      rcases List.mem_cons.mp hua with rfl | h1
      · exact le_rfl
      · exact ha'.1 u h1
    induction lb with
    | nil => simp [toL] at hbb
    | cons b0 bs ihb =>
      have hb' := List.pairwise_cons.mp hb
      have hbl : b ≤ b0 := by
        rcases List.mem_cons.mp hbb with rfl | h1
        · exact le_rfl
        · exact hb'.1 b h1
      rw [scanD_cons PI V V2 XU u0 b0 ex as bs (huX.trans hle)] at h
      rcases brec_true h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · -- b0 is finished
        rcases List.mem_cons.mp hbb with rfl | h3
        · exact Or.inr (Or.inl ((Nat.mul_le_mul_left _ hle).trans (le_of_ble h1)))
        · exact ihb hb'.2 h2 h3
      rcases brec_true h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
      · -- u0 is finished
        rcases List.mem_cons.mp hua with rfl | h5
        · exact Or.inl ((Nat.mul_le_mul_left _ hbl).trans (le_of_ble h3))
        · exact iha _ ha'.2 hb h4 u h5 huX b hbb
      · -- an exceptional pair
        obtain ⟨h5, h6, h7⟩ := flagged_true h4
        rcases List.mem_cons.mp hua with rfl | h9
        · rcases List.mem_cons.mp hbb with rfl | h10
          · exact Or.inr (Or.inr (isEx_sound _ _ _ h5))
          · left
            cases bs with
            | nil => simp [toL] at h10
            | cons b1 bs =>
              have h11 : PI * b1 ≤ V * u := h7 b1 bs rfl
              have hb1 := List.pairwise_cons.mp hb'.2
              have h12 : b ≤ b1 := by
                rcases List.mem_cons.mp h10 with rfl | h12
                · exact le_rfl
                · exact hb1.1 b h12
              exact (Nat.mul_le_mul_left _ h12).trans h11
        · exact iha _ ha'.2 hb h6 u h9 huX b hbb

/-! ### Two octaves, dropping, and the pieces of one check -/

lemma mem_halves (z : ℕ) (l : NatList) : z ∈ toL (halves l) ↔ ∃ y ∈ toL l, y / 2 = z := by
  induction l with
  | nil => simp [halves, toL]
  | cons y ys ih =>
    have h : halves (cons y ys) = cons (y / 2) (halves ys) := rfl
    rw [h]
    simp only [toL, List.mem_cons, ih, exists_eq_or_imp]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1.symm
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl h1.symm
      · exact Or.inr h1

lemma mem_twoOct (z : ℕ) (l : NatList) : z ∈ toL (twoOct l) ↔ z ∈ toL l ∨ ∃ y ∈ toL l, y / 2 = z := by
  have h : ∀ m : NatList, toL (NatList.rec (motive := fun _ => NatList) (halves l) (fun y _ ih => cons y ih) m) =
      toL m ++ toL (halves l) := by
    intro m
    induction m with
    | nil => rfl
    | cons y ys ih =>
      show y :: toL (NatList.rec (motive := fun _ => NatList) (halves l) (fun y _ ih => cons y ih) ys) =
        y :: toL ys ++ _
      rw [ih]
      rfl
  have h2 : toL (twoOct l) = toL l ++ toL (halves l) := h l
  rw [h2, List.mem_append, mem_halves]

lemma sorted_halves {l : NatList} (hl : SortedD l) : SortedD (halves l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    have hl' := List.pairwise_cons.mp hl
    have h : halves (cons y ys) = cons (y / 2) (halves ys) := rfl
    rw [h]
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hl'.2⟩
    obtain ⟨w, hw, rfl⟩ := (mem_halves z ys).mp hz
    exact Nat.div_le_div_right (hl'.1 w hw)

lemma sorted_twoOct {T : ℕ} {l : NatList} (hl : SortedD l) (ho : InOct T l) : SortedD (twoOct l) := by
  have h : ∀ m : NatList, toL (NatList.rec (motive := fun _ => NatList) (halves l) (fun y _ ih => cons y ih) m) =
      toL m ++ toL (halves l) := by
    intro m
    induction m with
    | nil => rfl
    | cons y ys ih =>
      show y :: toL (NatList.rec (motive := fun _ => NatList) (halves l) (fun y _ ih => cons y ih) ys) =
        y :: toL ys ++ _
      rw [ih]
      rfl
  have h2 : toL (twoOct l) = toL l ++ toL (halves l) := h l
  unfold SortedD
  rw [h2, List.pairwise_append]
  refine ⟨hl, sorted_halves hl, fun x hx z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := (mem_halves z l).mp hz
  have h3 := ho x hx
  have h4 := ho w hw
  omega

lemma dropGe_cons (c lim x : ℕ) (xs : NatList) :
    dropGe c lim (cons x xs) = if lim ≤ c * x then dropGe c lim xs else cons x xs := by
  have h : dropGe c lim (cons x xs) = Bool.rec (motive := fun _ => NatList) (cons x xs) (dropGe c lim xs)
      (Nat.ble lim (c * x)) := rfl
  rw [h]
  cases h1 : Nat.ble lim (c * x) with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma dropGe_spec (c lim : ℕ) {l : NatList} (hl : SortedD l) :
    SortedD (dropGe c lim l) ∧ ∀ x ∈ toL l, c * x < lim → x ∈ toL (dropGe c lim l) := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun x hx => by simp [toL] at hx⟩
  | cons y ys ih =>
    have hl' := List.pairwise_cons.mp hl
    rw [dropGe_cons]
    split_ifs with h
    · refine ⟨(ih hl'.2).1, fun x hx hx2 => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact (ih hl'.2).2 x hx hx2
    · exact ⟨hl, fun x hx _ => hx⟩

lemma lrec_all (G : ℕ × ℕ × List ℕ → Bool) (cs : List (ℕ × ℕ × List ℕ))
    (h : List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.rec (motive := fun _ => Bool)
      false ih (G t)) cs = true) : ∀ t ∈ cs, G t = true := by
  induction cs with
  | nil => intro t ht; simp at ht
  | cons t cs ih =>
    have h1 : List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.rec (motive := fun _ => Bool)
        false ih (G t)) (t :: cs) = Bool.rec (motive := fun _ => Bool) false
        (List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.rec (motive := fun _ => Bool)
          false ih (G t)) cs) (G t) := rfl
    rw [h1] at h
    rcases brec_true h with ⟨h2, h3⟩ | ⟨-, h3⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h2
      · exact ih h3 s hs
    · exact absurd h3 (by simp)

lemma checkP_sound (PI V V2 XU T2A T2B T2C : ℕ) (FA FB : List (ℕ × ℕ × ℕ)) (uA uB : ℕ)
    (cs : List (ℕ × ℕ × List ℕ)) (h : checkP PI V V2 XU T2A T2B T2C FA FB uA uB cs = true) :
    ∀ t ∈ cs, scanD (PI * t.1) (V * t.2.1) (V2 * t.2.1) XU t.2.2 (buildD T2A FA (cons uA nil))
      (dropGe t.1 (T2B * t.2.1) (twoOct (buildD T2C FB (cons uB nil)))) = true :=
  lrec_all (fun t => scanD (PI * t.1) (V * t.2.1) (V2 * t.2.1) XU t.2.2 (buildD T2A FA (cons uA nil))
      (dropGe t.1 (T2B * t.2.1) (twoOct (buildD T2C FB (cons uB nil))))) cs h

/-! ### The arithmetic of representatives -/

/-- Representatives of complementary divisors of A have a fixed product. -/
lemma rep_pair {A TA s0 a a2 y u : ℕ} (hA : a * a2 = A) (h1 : TA * TA < A * 2 ^ s0)
    (h2 : A * 2 ^ s0 < TA * TA + TA) (hy : Rep TA a y) (hu : Rep TA a2 u) :
    y * u = 2 * (A * 2 ^ s0) := by
  obtain ⟨⟨hy1, hy2⟩, s, hs⟩ := hy
  obtain ⟨⟨hu1, hu2⟩, t, ht⟩ := hu
  have h3 : y * u = A * 2 ^ (s + t) := by
    rw [hs, ht, ← hA]
    ring
  have h4 : TA * TA ≤ y * u := Nat.mul_le_mul hy1 hu1
  have h5 : y * u < 4 * (TA * TA) := by
    calc y * u < 2 * TA * (2 * TA) := Nat.mul_lt_mul'' hy2 hu2
      _ = 4 * (TA * TA) := by ring
  have h6 : TA ≤ TA * TA := Nat.le_mul_of_pos_left TA (by omega)
  have mono : ∀ i j : ℕ, i ≤ j → A * 2 ^ i ≤ A * 2 ^ j := fun i j hij =>
    Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hij)
  have dbl : ∀ i : ℕ, A * 2 ^ (i + 1) = 2 * (A * 2 ^ i) := fun i => by ring
  rcases lt_trichotomy (s + t) s0 with h | h | h
  · have h7 := mono _ _ h
    have h8 := dbl (s + t)
    rw [Nat.succ_eq_add_one] at h7
    omega
  · rw [h] at h3
    exfalso
    rcases Nat.lt_or_ge TA y with h7 | h7
    · have h8 : (TA + 1) * TA ≤ y * u := Nat.mul_le_mul h7 hu1
      have h9 : (TA + 1) * TA = TA * TA + TA := by ring
      omega
    · obtain rfl : y = TA := by omega
      rcases Nat.lt_or_ge y u with h8 | h8
      · have h9 : y * (y + 1) ≤ y * u := Nat.mul_le_mul_left y h8
        have h10 : y * (y + 1) = y * y + y := by ring
        omega
      · obtain rfl : u = y := by omega
        omega
  · rcases Nat.lt_or_ge (s0 + 1) (s + t) with h7 | h7
    · have h8 := mono _ _ h7
      have h9 := dbl (s0 + 1)
      have h10 := dbl s0
      rw [Nat.succ_eq_add_one] at h8
      omega
    · obtain h8 : s + t = s0 + 1 := by omega
      rw [h3, h8, dbl]

/-- The partner of `u` is the representative of the remaining odd part d of X = 2 ^ k * (d * a). -/
lemma partner {PI V V2 TA TB a d k y u X : ℕ} (hyu : y * u = PI) (hy : ∃ s, y = a * 2 ^ s)
    (hPu : PI ≤ u * u) (hu : 0 < u) (hu2 : u < 2 * TA) (hV : TB * TB * PI ≤ V * V)
    (hV2 : V2 * TA ≤ TB * PI) (hd : 2 * d ≤ TB) (hX : X = 2 ^ k * (d * a)) (h1 : V < X)
    (h2 : X < V2) : ∃ b, Rep TB d b ∧ PI * b = X * u := by
  obtain ⟨s, hs⟩ := hy
  have h3 : TB * PI ≤ V * u := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc TB * PI * (TB * PI) = TB * TB * PI * PI := by ring
      _ ≤ V * V * (u * u) := Nat.mul_le_mul hV hPu
      _ = V * u * (V * u) := by ring
  have h4 : V * u < X * u := Nat.mul_lt_mul_of_pos_right h1 hu
  have hsk : s ≤ k := by
    by_contra h
    have h5 : 2 ^ (k + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 2 * (X * u) ≤ d * PI := by
      calc 2 * (X * u) = 2 ^ (k + 1) * (d * a * u) := by rw [hX]; ring
        _ ≤ 2 ^ s * (d * a * u) := Nat.mul_le_mul_right _ h5
        _ = d * PI := by rw [← hyu, hs]; ring
    have h7 : d * PI ≤ TB * PI := Nat.mul_le_mul_right PI (by omega)
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hsk
  have h5 : PI * (d * 2 ^ i) = X * u := by
    rw [← hyu, hs, hX]
    ring
  refine ⟨d * 2 ^ i, ⟨⟨?_, ?_⟩, i, rfl⟩, h5⟩
  · by_contra h
    have h6 : PI * (d * 2 ^ i) ≤ PI * TB := Nat.mul_le_mul_left PI (by omega)
    rw [mul_comm PI TB] at h6
    omega
  · by_contra h
    have h6 : PI * (2 * TB) ≤ PI * (d * 2 ^ i) := Nat.mul_le_mul_left PI (by omega)
    have h7 : X * u ≤ V2 * (2 * TA) := Nat.mul_le_mul h2.le hu2.le
    have h8 : X * u < V2 * u := Nat.mul_lt_mul_of_pos_right h2 hu
    have h9 : V2 * u ≤ V2 * (2 * TA) := Nat.mul_le_mul_left V2 hu2.le
    have h10 : V2 * (2 * TA) = 2 * (V2 * TA) := by ring
    have h11 : PI * (2 * TB) = 2 * (TB * PI) := by ring
    omega

lemma inOct_single {T d x : ℕ} (h : Rep T d x) : InOct T (cons x nil) := by
  intro y hy
  obtain rfl : y = x := by simpa [toL] using hy
  exact h.1

lemma sorted_single (x : ℕ) : SortedD (cons x nil) := List.pairwise_singleton _ _

/-- A number b * 2 ^ w in [T / 2, 2T) lies in the two-octave list of the divisors of B. -/
lemma mem_twoOct_of {T b w : ℕ} (FB : List (ℕ × ℕ × ℕ)) (hB : ∀ t ∈ FB, t.1.Prime ∧ Lead t.1 t.2.1)
    {uB : ℕ} (huB : Rep T 1 uB) (hBT : 2 * value FB ≤ T) (hb : b ∣ value FB)
    (h1 : T ≤ 2 * (b * 2 ^ w)) (h2 : b * 2 ^ w < 2 * T) :
    b * 2 ^ w ∈ toL (twoOct (buildD (2 * T) FB (cons uB nil))) := by
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb (value_pos FB fun t ht => (hB t ht).1)
  obtain ⟨x, hx, hxr⟩ := rep_buildD FB hB b 1 uB (cons uB nil) (inOct_single huB) (sorted_single _)
    hb (by simp [toL]) huB (by omega)
  rw [mul_one] at hxr
  rw [mem_twoOct]
  rcases Nat.lt_or_ge (b * 2 ^ w) T with h3 | h3
  · -- the half of the member of the first octave
    have e : b * 2 ^ (w + 1) = 2 * (b * 2 ^ w) := by ring
    have h4 : Rep T b (b * 2 ^ (w + 1)) := ⟨⟨by rw [e]; omega, by rw [e]; omega⟩, w + 1, rfl⟩
    have h5 := rep_unique hxr h4
    right
    refine ⟨x, hx, ?_⟩
    rw [h5, e]
    omega
  · left
    have h4 : Rep T b (b * 2 ^ w) := ⟨⟨h3, h2⟩, w, rfl⟩
    rw [← rep_unique hxr h4]
    exact hx

end NatList

/-- `f x`, with x first reduced to a numeral (so that equal arguments give equal terms). -/
noncomputable def force (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

lemma force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

/-- Can `r` be the product of a sublist of `l`, where `s` is the product of `l`?  (Complete search.
The quotients are reduced to numerals first, so that the kernel checks equal subproblems once.) -/
noncomputable def subsetProd (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun _ r => Nat.beq r 1) (fun x _ ih s r =>
    (Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && force (r / x) (ih (s / x)))) ||
      (Nat.beq ((s / x) % r) 0 && ih (s / x) r)) l

lemma subsetProd_complete (l : List ℕ) (hl : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) (S : Finset ℕ)
    (hS : S ⊆ l.toFinset) : subsetProd l l.prod (∏ x ∈ S, x) = true := by
  induction l generalizing S with
  | nil =>
    obtain rfl : S = ∅ := by simpa using hS
    rfl
  | cons x xs ih =>
    have hx : 0 < x := hpos x List.mem_cons_self
    have hl' := List.nodup_cons.mp hl
    have hdvd : ∀ T : Finset ℕ, T ⊆ xs.toFinset → ∏ y ∈ T, y ∣ xs.prod := by
      intro T hT
      have h1 : ∏ y ∈ xs.toFinset, y = xs.prod := by
        simpa using List.prod_toFinset (fun y : ℕ => y) hl'.2
      rw [← h1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    have hs : (x :: xs).prod / x = xs.prod := by
      rw [List.prod_cons, Nat.mul_div_cancel_left _ hx]
    have hstep : ∀ s r, subsetProd (x :: xs) s r =
        ((Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && subsetProd xs (s / x) (r / x))) ||
          (Nat.beq ((s / x) % r) 0 && subsetProd xs (s / x) r)) := fun s r => by
      rw [← force_eq (r / x) (subsetProd xs (s / x))]
      rfl
    have hb0 : ∀ m : ℕ, m = 0 → Nat.beq m 0 = true := fun m hm => by rw [hm]; rfl
    rw [hstep, hs]
    by_cases hxS : x ∈ S
    · have hT : S.erase x ⊆ xs.toFinset := by
        intro y hy
        have h1 := Finset.mem_erase.mp hy
        have h2 := hS h1.2
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left h1.1
      have hp : ∏ y ∈ S, y = x * ∏ y ∈ S.erase x, y := (Finset.mul_prod_erase S _ hxS).symm
      rw [hp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hx,
        hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      rfl
    · have hT : S ⊆ xs.toFinset := by
        intro y hy
        have h2 := hS hy
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left (fun h => hxS (h ▸ hy))
      rw [hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      simp

namespace NatList

/-- The divisors of the product of the prime powers in `F` (with repetitions if `F` repeats a prime). -/
def divL : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => [1]
  | t :: F => (List.range (t.2.2 + 1)).flatMap fun j => (divL F).map fun d => t.1 ^ j * d

lemma mem_divL (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime) (c : ℕ) (hc : c ∣ value F) :
    c ∈ divL F := by
  induction F generalizing c with
  | nil =>
    obtain rfl : c = 1 := by simpa [value] using hc
    simp [divL]
  | cons t F ih =>
    have hv : value (t :: F) = t.1 ^ t.2.2 * value F := by simp [value]
    rw [hv] at hc
    obtain ⟨c1, c2, h1, h2, rfl⟩ := (Nat.dvd_mul).mp hc
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (hF t List.mem_cons_self)).mp h1
    have h3 := ih (fun s hs => hF s (List.mem_cons_of_mem _ hs)) c2 h2
    simp only [divL, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, by omega, c2, h3, rfl⟩

lemma pow2_of_dvd {x : ℕ} (h : x ∣ 2 ^ 1024) : ∃ r, x = 2 ^ r := by
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨r, hr⟩

/-- The divisors of M = P * Q strictly between P and Q are exceptional, or their codivisor is.  The
pieces are the divisors c of the third part, each scanned with a power of two f; the exceptions are
given multiplied by 2 ^ v * f. -/
lemma window (P Q E v s0 TA TB XU uA : ℕ) (FA FB FC : List (ℕ × ℕ × ℕ))
    (groups : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ)))
    (hA : ∀ t ∈ FA, t.1.Prime ∧ Lead t.1 t.2.1) (hB : ∀ t ∈ FB, t.1.Prime ∧ Lead t.1 t.2.1)
    (hC : ∀ t ∈ FC, t.1.Prime)
    (hM : 2 ^ E * (value FC * (value FA * value FB)) = P * Q) (hpos : 0 < P * Q)
    (hTA1 : TA * TA < value FA * 2 ^ s0) (hTA2 : value FA * 2 ^ s0 < TA * TA + TA)
    (hXU : (XU - 1) * (XU - 1) < 2 * (value FA * 2 ^ s0))
    (hV : TB * TB * (2 * (value FA * 2 ^ s0)) ≤ P * 2 ^ v * (P * 2 ^ v))
    (hV2 : Q * 2 ^ v * TA ≤ TB * (2 * (value FA * 2 ^ s0)))
    (hA2 : 2 * value FA ≤ TA) (hB2 : 2 * (value FC * value FB) ≤ TB) (huA : Rep TA 1 uA)
    (hg : ∀ g ∈ groups, (Rep g.1 1 g.2.1 ∧ 2 * value FB ≤ g.1) ∧
      ∀ t ∈ g.2.2, (∃ r, t.2.1 = 2 ^ r) ∧ TB * t.2.1 ≤ g.1 * t.1 ∧ g.1 * t.1 ≤ 2 * TB * t.2.1)
    (hcov : ∀ c, c ∣ value FC → ∃ g ∈ groups, ∃ t ∈ g.2.2, t.1 = c)
    (hchk : ∀ g ∈ groups, ∀ t ∈ g.2.2, scanD (2 * (value FA * 2 ^ s0) * t.1) (P * 2 ^ v * t.2.1)
      (Q * 2 ^ v * t.2.1) XU t.2.2 (buildD (2 * TA) FA (cons uA nil))
      (dropGe t.1 (2 * TB * t.2.1) (twoOct (buildD (2 * g.1) FB (cons g.2.1 nil)))) = true)
    (p q : ℕ) (hpq : p * q = P * Q) (h1 : P < p) (h2 : p < Q) :
    (∃ g ∈ groups, ∃ t ∈ g.2.2, p * 2 ^ v * t.2.1 ∈ t.2.2) ∨
      (∃ g ∈ groups, ∃ t ∈ g.2.2, q * 2 ^ v * t.2.1 ∈ t.2.2) := by
  have hvB : 0 < value FB := value_pos FB fun t ht => (hB t ht).1
  have hvC : 0 < value FC := value_pos FC hC
  have repA : ∀ a, a ∣ value FA → ∃ y ∈ toL (buildD (2 * TA) FA (cons uA nil)), Rep TA a y := by
    intro a ha
    have h := rep_buildD FA hA a 1 uA (cons uA nil) (inOct_single huA) (sorted_single _) ha
      (by simp [toL]) huA (by omega)
    rwa [mul_one] at h
  have hsA := (inv_buildD FA (fun t ht => (hA t ht).2) (inOct_single huA) (sorted_single uA)).2
  -- one half: the representative u of the codivisor of the FA part is large
  have key : ∀ j c a b a2 y u : ℕ, c ∣ value FC → b ∣ value FB → a * a2 = value FA →
      Rep TA a y → Rep TA a2 u → u ∈ toL (buildD (2 * TA) FA (cons uA nil)) →
      2 * (value FA * 2 ^ s0) ≤ u * u → P < 2 ^ j * (c * (a * b)) → 2 ^ j * (c * (a * b)) < Q →
      ∃ g ∈ groups, ∃ t ∈ g.2.2, 2 ^ j * (c * (a * b)) * 2 ^ v * t.2.1 ∈ t.2.2 := by
    intro j c a b a2 y u hc hb haa hy hu huL hPu h3 h4
    have hu0 : 0 < u := by have := hu.1; omega
    have hv0 : 0 < 2 ^ v := by positivity
    have hcb : c * b ≤ value FC * value FB :=
      Nat.mul_le_mul (Nat.le_of_dvd hvC hc) (Nat.le_of_dvd hvB hb)
    have h3' : P * 2 ^ v < 2 ^ j * (c * (a * b)) * 2 ^ v := Nat.mul_lt_mul_of_pos_right h3 hv0
    have h4' : 2 ^ j * (c * (a * b)) * 2 ^ v < Q * 2 ^ v := Nat.mul_lt_mul_of_pos_right h4 hv0
    obtain ⟨b1, hb1, hb2⟩ := partner (X := 2 ^ j * (c * (a * b)) * 2 ^ v) (k := j + v) (d := c * b)
      (rep_pair haa hTA1 hTA2 hy hu) hy.2 hPu hu0 hu.1.2 hV hV2 (by omega) (by ring) h3' h4'
    have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc hvC
    obtain ⟨g, hgm, t, htm, hct⟩ := hcov c hc
    obtain ⟨⟨hgu, hgB⟩, hgt⟩ := hg g hgm
    obtain ⟨⟨r, hr⟩, hw1, hw2⟩ := hgt t htm
    rw [hct] at hw1 hw2
    obtain ⟨⟨hb1a, hb1b⟩, s, hs⟩ := hb1
    have hf0 : 0 < t.2.1 := by rw [hr]; positivity
    -- the member x = b * 2 ^ (s + r) of the two-octave list: c * x = f * b1
    have hx : c * (b * 2 ^ (s + r)) = t.2.1 * b1 := by rw [hs, hr, pow_add]; ring
    have hx1 : g.1 ≤ 2 * (b * 2 ^ (s + r)) := by
      have h5 : g.1 * c ≤ 2 * (b * 2 ^ (s + r)) * c := by
        calc g.1 * c ≤ 2 * TB * t.2.1 := hw2
          _ ≤ 2 * b1 * t.2.1 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (c * (b * 2 ^ (s + r))) := by rw [hx]; ring
          _ = 2 * (b * 2 ^ (s + r)) * c := by ring
      exact Nat.le_of_mul_le_mul_right h5 hc0
    have hx2 : b * 2 ^ (s + r) < 2 * g.1 := by
      have h5 : (b * 2 ^ (s + r)) * c < 2 * g.1 * c := by
        calc (b * 2 ^ (s + r)) * c = t.2.1 * b1 := by rw [← hx]; ring
          _ < t.2.1 * (2 * TB) := Nat.mul_lt_mul_of_pos_left hb1b hf0
          _ = 2 * (TB * t.2.1) := by ring
          _ ≤ 2 * (g.1 * c) := by omega
          _ = 2 * g.1 * c := by ring
      exact Nat.lt_of_mul_lt_mul_right h5
    have hx3 : c * (b * 2 ^ (s + r)) < 2 * TB * t.2.1 := by
      calc c * (b * 2 ^ (s + r)) = t.2.1 * b1 := hx
        _ < t.2.1 * (2 * TB) := Nat.mul_lt_mul_of_pos_left hb1b hf0
        _ = 2 * TB * t.2.1 := by ring
    have hinvB := inv_buildD FB (fun t ht => (hB t ht).2) (inOct_single hgu) (sorted_single g.2.1)
    have hsB := sorted_twoOct hinvB.2 hinvB.1
    have hmem := mem_twoOct_of FB hB hgu hgB hb hx1 hx2
    have hdrop := dropGe_spec c (2 * TB * t.2.1) hsB
    have hmem2 := hdrop.2 _ hmem hx3
    have hXu : XU ≤ u := by
      by_contra h
      have h5 : u * u ≤ (XU - 1) * (XU - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hscan := hchk g hgm t htm
    rw [hct] at hscan
    have h5 := scanD_sound _ _ _ XU t.2.2 _ _ hsA hdrop.1 hscan u huL hXu _ hmem2
    have hP : 2 * (value FA * 2 ^ s0) * c * (b * 2 ^ (s + r)) =
        t.2.1 * (2 ^ j * (c * (a * b)) * 2 ^ v) * u := by
      calc 2 * (value FA * 2 ^ s0) * c * (b * 2 ^ (s + r))
          = 2 * (value FA * 2 ^ s0) * (c * (b * 2 ^ (s + r))) := by ring
        _ = 2 * (value FA * 2 ^ s0) * (t.2.1 * b1) := by rw [hx]
        _ = t.2.1 * (2 * (value FA * 2 ^ s0) * b1) := by ring
        _ = t.2.1 * (2 ^ j * (c * (a * b)) * 2 ^ v * u) := by rw [hb2]
        _ = t.2.1 * (2 ^ j * (c * (a * b)) * 2 ^ v) * u := by ring
    rw [hP] at h5
    have h6 : P * 2 ^ v * t.2.1 * u < t.2.1 * (2 ^ j * (c * (a * b)) * 2 ^ v) * u := by
      have h7 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h3' hf0) hu0
      have e1 : P * 2 ^ v * t.2.1 * u = t.2.1 * (P * 2 ^ v) * u := by ring
      rw [e1]
      exact h7
    have h7 : t.2.1 * (2 ^ j * (c * (a * b)) * 2 ^ v) * u < Q * 2 ^ v * t.2.1 * u := by
      have h8 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h4' hf0) hu0
      have e1 : Q * 2 ^ v * t.2.1 * u = t.2.1 * (Q * 2 ^ v) * u := by ring
      rw [e1]
      exact h8
    rcases h5 with h5 | h5 | ⟨e, he, h5⟩
    · omega
    · omega
    · refine ⟨g, hgm, t, htm, ?_⟩
      have h8 := Nat.eq_of_mul_eq_mul_right hu0 h5
      rw [h8, Nat.mul_comm t.2.1] at he
      exact he
  have hdvd : p ∣ 2 ^ E * (value FC * (value FA * value FB)) := by
    rw [hM]
    exact ⟨q, hpq.symm⟩
  obtain ⟨j', cab, hj', hcab, rfl⟩ := (Nat.dvd_mul).mp hdvd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hj'
  obtain ⟨c, ab, hc, hab, rfl⟩ := (Nat.dvd_mul).mp hcab
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hab
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨y, hyL, hy⟩ := repA a ⟨a', ha'⟩
  obtain ⟨u, huL, hu⟩ := repA a' ⟨a, by rw [ha']; ring⟩
  have hyu := rep_pair ha'.symm hTA1 hTA2 hy hu
  by_cases hbig : 2 * (value FA * 2 ^ s0) ≤ u * u
  · exact Or.inl (key j c a b a' y u hc hb ha'.symm hy hu huL hbig h1 h2)
  · right
    have hbig' : 2 * (value FA * 2 ^ s0) ≤ y * y := by
      rw [← hyu] at hbig ⊢
      have h3 : u < y := by
        by_contra h
        exact hbig (Nat.mul_le_mul_right u (by omega))
      exact Nat.mul_le_mul_left y h3.le
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := hb
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hp0 : 0 < 2 ^ j * (c * (a * b)) := by omega
    have hq : q = 2 ^ i * (c' * (a' * b')) := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [hpq, ← hM, hc', ha', hb']
      ring
    have h3 : P < q := by
      by_contra h
      have h4 : 2 ^ j * (c * (a * b)) * q < Q * P :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : q ≤ P))
          (Nat.mul_lt_mul_of_pos_right h2 (Nat.pos_of_mul_pos_right hpos))
      rw [hpq, mul_comm Q P] at h4
      exact lt_irrefl _ h4
    have h4 : q < Q := by
      by_contra h
      have h5 : P * Q < 2 ^ j * (c * (a * b)) * q :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_mul_pos_left hpos))
          (Nat.mul_le_mul_left _ (by omega : Q ≤ q))
      rw [hpq] at h5
      exact lt_irrefl _ h5
    rw [hq] at h3 h4 ⊢
    exact key i c' a' b' a u y ⟨c, by rw [hc']; ring⟩ ⟨b, by rw [hb']; ring⟩ (by rw [ha']; ring)
      hu hy hyL hbig' h3 h4

end NatList

/-- The odd primes below 80 with their leading powers of two. -/
def oddPrimes : List (ℕ × ℕ) := [(3, 2), (5, 4), (7, 4), (11, 8), (13, 8), (17, 16), (19, 16),
  (23, 16), (29, 16), (31, 16), (37, 32), (41, 32), (43, 32), (47, 32), (53, 32), (59, 32), (61, 32),
  (67, 64), (71, 64), (73, 64), (79, 64)]

lemma oddPrimes_spec (t : ℕ × ℕ × ℕ) (h : (t.1, t.2.1) ∈ oddPrimes) :
    t.1.Prime ∧ NatList.Lead t.1 t.2.1 := by
  have key : ∀ s ∈ oddPrimes, s.1.Prime ∧ s.2 ≤ s.1 ∧ s.1 < 2 * s.2 ∧ s.2 = 2 ^ Nat.log 2 s.2 := by
    unfold oddPrimes
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := key _ h
  exact ⟨h1, h2, h3, _, h4⟩

/-- The elementary side conditions for one value of n, all checked by evaluation. -/
def SideOk (n P Q E v s0 TA TB PI V V2 XU T2A T2B uA : ℕ) (W ord : List ℕ)
    (FA FB FC : List (ℕ × ℕ × ℕ)) (groups : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ))) : Prop :=
  (W.length = n ∧ W.Nodup ∧ (∀ x ∈ W, 1 ≤ x ∧ x ≤ 2 * n) ∧ W.prod = P) ∧
  (P * Q = (2 * n).factorial ∧ P ≤ Q) ∧
  (2 ^ E * (NatList.value FC * (NatList.value FA * NatList.value FB)) = P * Q ∧
    ∀ t ∈ FC ++ (FA ++ FB), (t.1, t.2.1) ∈ oddPrimes) ∧
  (PI = 2 * (NatList.value FA * 2 ^ s0) ∧ V = P * 2 ^ v ∧ V2 = Q * 2 ^ v ∧ T2A = 2 * TA ∧
    T2B = 2 * TB) ∧
  (TA * TA < NatList.value FA * 2 ^ s0 ∧ NatList.value FA * 2 ^ s0 < TA * TA + TA ∧
    (XU - 1) * (XU - 1) < PI ∧ TB * TB * PI ≤ V * V ∧ V2 * TA ≤ TB * PI) ∧
  (2 * NatList.value FA ≤ TA ∧ 2 * (NatList.value FC * NatList.value FB) ≤ TB) ∧
  (TA ≤ uA ∧ uA < 2 * TA ∧ uA ∣ 2 ^ 1024) ∧
  (∀ g ∈ groups, (g.1 ≤ g.2.1 ∧ g.2.1 < 2 * g.1 ∧ g.2.1 ∣ 2 ^ 1024 ∧ 2 * NatList.value FB ≤ g.1) ∧
    ∀ t ∈ g.2.2, t.2.1 ∣ 2 ^ 1024 ∧ TB * t.2.1 ≤ g.1 * t.1 ∧ g.1 * t.1 ≤ 2 * TB * t.2.1) ∧
  (∀ c ∈ NatList.divL FC, ∃ g ∈ groups, ∃ t ∈ g.2.2, t.1 = c) ∧
  ((∀ g ∈ groups, ∀ t ∈ g.2.2, t.2.2 = []) ∨ (ord.Nodup ∧
    (∀ x ∈ List.range (2 * n + 1), x ≤ 1 ∨ x ∈ ord) ∧ (∀ x ∈ ord, 0 < x) ∧
    ∀ g ∈ groups, ∀ t ∈ g.2.2, ∀ e ∈ t.2.2,
      e % (t.2.1 * 2 ^ v) ≠ 0 ∨ subsetProd ord ord.prod (e / (t.2.1 * 2 ^ v)) = false))

noncomputable instance (n P Q E v s0 TA TB PI V V2 XU T2A T2B uA : ℕ) (W ord : List ℕ)
    (FA FB FC : List (ℕ × ℕ × ℕ)) (groups : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ))) :
    Decidable (SideOk n P Q E v s0 TA TB PI V V2 XU T2A T2B uA W ord FA FB FC groups) := by
  unfold SideOk
  infer_instance

lemma balanced (n P Q E v s0 TA TB PI V V2 XU T2A T2B uA : ℕ) (W ord : List ℕ)
    (FA FB FC : List (ℕ × ℕ × ℕ)) (groups : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ)))
    (hside : SideOk n P Q E v s0 TA TB PI V V2 XU T2A T2B uA W ord FA FB FC groups)
    (hchk : ∀ g ∈ groups, NatList.checkP PI V V2 XU T2A T2B (2 * g.1) FA FB uA g.2.1 g.2.2 = true)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n))
    (hopt : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  obtain ⟨⟨hWl, hWn, hWr, hWp⟩, ⟨hPQ, hle⟩, ⟨hval, hprime⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hTA1, hTA2, hXU, hV, hV2⟩, ⟨hA2, hB2⟩, ⟨huA1, huA2, huA3⟩, hgr, hcov, hex⟩ := hside
  have hpr : ∀ t ∈ FC ++ (FA ++ FB), t.1.Prime ∧ NatList.Lead t.1 t.2.1 :=
    fun t ht => oddPrimes_spec t (hprime t ht)
  have hWs : W.toFinset ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx
    exact Finset.mem_Icc.mpr (hWr x (List.mem_toFinset.mp hx))
  have hWc : W.toFinset.card = n := by rw [List.toFinset_card_of_nodup hWn, hWl]
  have hWpr : ∏ x ∈ W.toFinset, x = P := by
    rw [← hWp]
    simpa using List.prod_toFinset (fun y : ℕ => y) hWn
  have hfac : ∏ x ∈ Finset.Icc 1 (2 * n), x = (2 * n).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    rfl
  have hpos : 0 < P * Q := by rw [hPQ]; exact Nat.factorial_pos _
  have hprodS : (∏ x ∈ S, x) * ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm]
    exact Finset.prod_sdiff hS
  have hprodW : P * ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm, ← hWpr]
    exact Finset.prod_sdiff hWs
  have hWQ : ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hpos) hprodW
  have hdiff : ∀ T : Finset ℕ, OMA.S_oeis_a352813.diff (2 * n) T =
      Int.natAbs (((∏ x ∈ T, x : ℕ) : ℤ) - ((∏ x ∈ Finset.Icc 1 (2 * n) \ T, x : ℕ) : ℤ)) := by
    intro T
    unfold OMA.S_oeis_a352813.diff
    push_cast
    rfl
  have hoptW := hopt _ hWs
  rw [hdiff, hdiff, hWpr, hWQ] at hoptW
  -- exceptional numbers are not subset products
  have hnot : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) → ∀ g ∈ groups, ∀ t ∈ g.2.2,
      (∏ x ∈ T, x) * 2 ^ v * t.2.1 ∉ t.2.2 := by
    intro T hT g hg t ht hmem
    rcases hex with hex | ⟨hon, hor, hop, hoe⟩
    · rw [hex g hg t ht] at hmem
      simp at hmem
    · have h1 : T.erase 1 ⊆ ord.toFinset := by
        intro y hy
        have h2 := Finset.mem_erase.mp hy
        have h3 := Finset.mem_Icc.mp (hT h2.2)
        rcases hor y (List.mem_range.mpr (by omega)) with h4 | h4
        · omega
        · exact List.mem_toFinset.mpr h4
      have h2 : ∏ x ∈ T.erase 1, x = ∏ x ∈ T, x := Finset.prod_erase T rfl
      have h3 := subsetProd_complete ord hon hop _ h1
      have hf : 0 < t.2.1 * 2 ^ v := by
        obtain ⟨r, hr⟩ := NatList.pow2_of_dvd ((hgr g hg).2 t ht).1
        rw [hr]
        positivity
      have e1 : (∏ x ∈ T, x) * 2 ^ v * t.2.1 = (∏ x ∈ T, x) * (t.2.1 * 2 ^ v) := by ring
      rcases hoe g hg t ht _ hmem with h4 | h4
      · rw [e1] at h4
        exact h4 (Nat.mul_mod_left _ _)
      · rw [e1, Nat.mul_div_cancel _ hf, ← h2, h3] at h4
        exact absurd h4 (by simp)
  generalize hp : ∏ x ∈ S, x = p at *
  generalize hq : ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = q at *
  by_cases h1 : p = P
  · exact ⟨W.toFinset, hWs, hWc, by rw [hWpr, h1]⟩
  by_cases h2 : p = Q
  · refine ⟨Finset.Icc 1 (2 * n) \ W.toFinset, Finset.sdiff_subset, ?_, by rw [hWQ, h2]⟩
    rw [Finset.card_sdiff_of_subset hWs, Nat.card_Icc, hWc]
    omega
  exfalso
  have hP0 : 0 < P := Nat.pos_of_mul_pos_right hpos
  have hQ0 : 0 < Q := Nat.pos_of_mul_pos_left hpos
  have h3 : P < p := by
    by_contra h
    have h4 : p < P := by omega
    have h5 : Q < q := by
      by_contra h5
      have h6 : p * q < P * Q :=
        lt_of_le_of_lt (Nat.mul_le_mul_left p (by omega : q ≤ Q)) (Nat.mul_lt_mul_of_pos_right h4 hQ0)
      omega
    omega
  have h4 : p < Q := by
    by_contra h
    have h4 : Q < p := by omega
    have h5 : q < P := by
      by_contra h5
      have h6 : P * Q < p * q :=
        lt_of_lt_of_le (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right h4 hP0)
          (Nat.mul_le_mul_left p (by omega : P ≤ q))
      omega
    omega
  have hg' : ∀ g ∈ groups, (NatList.Rep g.1 1 g.2.1 ∧ 2 * NatList.value FB ≤ g.1) ∧
      ∀ t ∈ g.2.2, (∃ r, t.2.1 = 2 ^ r) ∧ TB * t.2.1 ≤ g.1 * t.1 ∧ g.1 * t.1 ≤ 2 * TB * t.2.1 := by
    intro g hg
    obtain ⟨⟨h5, h6, h7, h8⟩, h9⟩ := hgr g hg
    obtain ⟨r, hr⟩ := NatList.pow2_of_dvd h7
    exact ⟨⟨⟨⟨h5, h6⟩, r, by rw [one_mul, hr]⟩, h8⟩, fun t ht =>
      ⟨NatList.pow2_of_dvd (h9 t ht).1, (h9 t ht).2⟩⟩
  have hchk' : ∀ g ∈ groups, ∀ t ∈ g.2.2, NatList.scanD (2 * (NatList.value FA * 2 ^ s0) * t.1)
      (P * 2 ^ v * t.2.1) (Q * 2 ^ v * t.2.1) XU t.2.2
      (NatList.buildD (2 * TA) FA (NatList.cons uA NatList.nil))
      (NatList.dropGe t.1 (2 * TB * t.2.1)
        (NatList.twoOct (NatList.buildD (2 * g.1) FB (NatList.cons g.2.1 NatList.nil)))) = true :=
    fun g hg => NatList.checkP_sound _ _ _ _ _ _ _ _ _ _ _ _ (hchk g hg)
  obtain ⟨rA, hrA⟩ := NatList.pow2_of_dvd huA3
  rcases NatList.window P Q E v s0 TA TB XU uA FA FB FC groups
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_left _ ht)))
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_right _ ht)))
      (fun t ht => (hpr t (List.mem_append_left _ ht)).1) hval hpos hTA1 hTA2 hXU hV hV2 hA2 hB2
      ⟨⟨huA1, huA2⟩, rA, by rw [one_mul, hrA]⟩ hg'
      (fun c hc => hcov c (NatList.mem_divL FC (fun t ht => (hpr t (List.mem_append_left _ ht)).1) c hc))
      hchk' p q hprodS h3 h4 with ⟨g, hg, t, ht, h5⟩ | ⟨g, hg, t, ht, h5⟩
  · exact hnot S hS g hg t ht (by rw [hp]; exact h5)
  · exact hnot _ Finset.sdiff_subset g hg t ht (by rw [hq]; exact h5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_0 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1130346869784857775076325659476215474243669261747659904668 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(1, 1, []), (16399, 16384, []),
    (1085703247, 1073741824, []), (17804447547553, 17592186044416, []), (33263, 32768, [])] = true)
    :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_1 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1112507195397989197713641714400940916669701871694747385156 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(545479937, 536870912, []), (1068911,
    1048576, []), (17529071489, 17179869184, []), (1106427169, 1073741824, []), (1081621, 1048576,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_2 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1094810898546483537092533945879186819373789328666729134066 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(17737502779, 17179869184, []), (529,
    512, []), (574337017663, 549755813888, []), (35977959323, 34359738368, []), (1073, 1024, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_3 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1077741345541802035285090410825911513023773688204286529370 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(17596127, 16777216, []), (34481,
    32768, []), (565453919, 536870912, []), (35691199, 33554432, []), (585299972401, 549755813888,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_4 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1061569064489702776466740397515595100742786230516388746560 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(34891, 32768, []), (572177509,
    536870912, []), (1160579333, 1073741824, []), (19032340481867, 17592186044416, []), (567617,
    524288, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_5 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1041685356726107927375792086219777502601922388529609352764 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(35557, 32768, []), (18240449,
    16777216, []), (1142629, 1048576, []), (1151329, 1048576, []), (18880644271, 17179869184, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_6 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1027454368655440116353442501943260286541222211766334665856 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(18457339, 16777216, []), (18588623,
    16777216, []), (37438043, 33554432, []), (613946467157, 549755813888, []), (1147, 1024,
    [190911994652833049253694225738671914863355083269926928605241977527956906401912131299517164566026156769280])]
    = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_7 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    1008209645829427710427987803675852705731917321223364817798 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(18809653, 16777216, []), (36859,
    32768, []), (604450741, 536870912, []), (609053041, 536870912, []), (38152661, 33554432, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_8 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    989934913987445392078244687835320008272955912744358901172 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(1226040917, 1073741824, []),
    (599633, 524288, []), (9833381567, 8589934592, []), (19804724747, 17179869184, []), (1240619287,
    1073741824, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_9 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    977597292786904021687633002790240410156686929079057214848 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(37, 32, []), (606763, 524288, []),
    (1189, 1024, []), (19498411, 16777216, []), (1230731, 1048576, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_10 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    962168385209071738563149590833246198200823240384646387162 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(20182757669, 17179869184, []),
    (39549707, 33554432, []), (648575645093, 549755813888, []), (19343, 16384, []), (317205857,
    268435456, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_11 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    947730359230562897211806597258909662738110810853340955952 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(40019977, 33554432, []),
    (656287602823, 549755813888, []), (19573, 16384, []), (628981, 524288, []), (39401, 32768, [])]
    = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_12 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    932953986778927975962848271069157670084293956548885916128 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(39701, 32768, []), (651056699,
    536870912, []), (1275797, 1048576, []), (20921795003, 17179869184, []), (10232447, 8388608, [])]
    = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_13 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    924554319612977350834286229448438203208902629699443383562 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(640987, 524288, []), (1290967,
    1048576, []), (21170567833, 17179869184, []), (1271, 1024, []), (20843129, 16777216, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_14 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    902972478697185489022643317178466402803702279306294119202 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(21001829, 16777216, []), (1315609,
    1048576, []), (674896613, 536870912, []), (42277273, 33554432, []), (20677, 16384, [])] = true)
    :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_15 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    894842744124469572074016161583365519929977592450122896756 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(339082123, 268435456, []),
    (682921543, 536870912, []), (687779051, 536870912, []), (41, 32, []), (672359, 524288, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_16 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    872763406986739074287825801967921691369178217416699727990 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(42439, 32768, []), (695957161,
    536870912, []), (1363783, 1048576, []), (22364677417, 17179869184, []), (667, 512, [])] = true)
    :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_17 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    866878908370579897946703156533885347432165792686056556232 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(10938133, 8388608, []),
    (45363513929, 34359738368, []), (22186421, 16777216, []), (363835117979, 274877906944, []),
    (21689, 16384, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_18 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    845489550518403478216331245656424138513891398122427861492 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(1369, 1024, []), (22450231,
    16777216, []), (43993, 32768, []), (721441207, 536870912, []), (352843, 262144, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_19 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    837877352149260724193571895437647121658068008165120566354 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(22103, 16384, []), (1463339159,
    1073741824, []), (23997298868441, 17592186044416, []), (715691, 524288, []), (11736616709,
    8589934592, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_20 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    818318808819324349426770506192985177540855190621329045526 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(724201, 524288, []), (23272297,
    16777216, []), (1457837, 1048576, []), (713, 512, []), (11692487, 8388608, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_21 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    803486023937445119752696913014985243201275871746054817590 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(47204489, 33554432, []),
    (774106415111, 549755813888, []), (378600539, 268435456, []), (23716519, 16777216, []),
    (762133543, 536870912, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_22 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    787615757524618188991452552995441526357551074254094876480 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    784637716923335095479473677900958302012794430558004314112 [(47027, 32768, []), (771195773,
    536870912, []), (23, 16, []), (377177, 262144, []), (24971174681, 17179869184, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_23 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    775894932584754496493759349924980547024749228907740760378 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(1564259101, 1073741824,
    [200185735705338402459692431702967082015857984925279658806656248247747461362109412127045530419200000000000000000]),
    (765049, 524288, []), (12546038551, 8589934592, []), (24584953, 16777216, []), (403168644247,
    274877906944, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_24 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    763099064131332758170773813419471122710997742374029893266 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(25447824887, 17179869184, []),
    (1517, 1024, []), (24877283, 16777216, []), (12167, 8192, []), (50459971, 33554432, [])] = true)
    :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_25 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    750960690894885259366360656260094593717715699812406936322 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(827493064429, 549755813888, []),
    (24679, 16384, []), (404710921, 268435456, []), (793063, 524288, []), (13005440137, 8589934592,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_26 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    739252218377228609477937131750112650126279062924841459102 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(820897577, 536870912, []),
    (13461899365223, 8796093022208, []), (802493, 524288, []), (808201, 524288, []), (1627741,
    1048576, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_27 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    727493169304420095011161885751966637664037084193269219562 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(26693324659, 17179869184, []),
    (13055191, 8388608, []), (817811, 524288, []), (419530327, 268435456, []), (26280467, 16777216,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_28 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    716150586552940215431751596382921629809832842208440163504 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(26480567, 16777216, []),
    (434254818233, 274877906944, []), (26071, 16384, []), (427538329, 268435456, []), (861074989,
    536870912, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_29 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    703154782654933762447469410869513620741178988697640064094 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(53939969, 33554432, []), (26381,
    16384, []), (432622019, 268435456, []), (847757, 524288, []), (13902367043, 8589934592, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_30 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    693136295491692609264757688748687853426530085464501632730 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(14008219943, 8589934592, []),
    (877511203, 536870912, []), (28198941091, 17179869184, []), (841, 512, []), (13791559, 8388608,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_31 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    681181195696967082370985991779841320093017145300838812090 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(1739999, 1048576, []), (28534243601,
    17179869184, []), (851, 512, []), (13955549, 8388608, []), (27347, 16384, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_32 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    676588416289233091080353683148398319947056228437897799986 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(448463453, 268435456, []),
    (28306813, 16777216, []), (464203426387, 274877906944, []), (909643261, 536870912, []),
    (14917239837139, 8796093022208, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_33 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    666039506107999425900861369190366651636998071320213711846 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(444889, 262144, []), (27869, 16384,
    []), (56129, 32768, []), (920459471, 536870912, []), (450179, 262144, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_34 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    655445028280194556984092630550010872448710721299213493736 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(14466563, 8388608, []), (906223,
    524288, []), (913123, 524288, []), (14974304077, 8589934592, []), (29343331, 16777216, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_35 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    645691088797926081329247130982255246622353753886679727108 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(481201285069, 274877906944, []),
    (899, 512, []), (14742701, 8388608, []), (29692241, 16777216, []), (29903437, 16777216, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_36 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    633517022356758108536603140452855140765856298856554574560 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(29233, 16384, []), (479391967,
    268435456, []), (483042067, 268435456, []), (30259007, 16777216, []), (15522622099, 8589934592,
    [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_37 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    624089402296432964571067303200527831302515684121443655088 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(972377279, 536870912, []), (29, 16,
    []), (475571, 262144, []), (964627, 524288, []), (15818918173, 8589934592, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_38 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    613719615408109417644834292313703417616923289517287244104 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(943, 512, []), (15464257, 8388608,
    []), (976097, 524288, []), (16007014703, 8589934592, []), (31367009, 16777216, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_39 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    604033599198059882533811832209206521033814802023022970520 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(514387580591, 274877906944, []),
    (15341, 8192, []), (961, 512, []), (1043360820367, 549755813888, []), (31117, 16384, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_40 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    594615914781683881536601605972916696840702724526502912756 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(510287683, 268435456, []), (498847,
    262144, []), (31487, 16384, []), (516355313, 268435456, []), (1011839, 524288, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_41 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    585157549223120511204630212452668817251508089459803502690 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(16593147761, 8589934592, []), (31,
    16, []), (508369, 262144, []), (33656800657, 17179869184, []), (551937873974143,
    281474976710656, [])] = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_42 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    576034167444756260238582805786263050064430764385049696732 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(16460893, 8388608, []), (1031153,
    524288, []), (33136241, 16777216, []), (16656623, 8388608, []), (535262831, 268435456, [])] =
    true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def window_40_43 : PLift (NatList.checkP
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    565581020831142374142529743525478347117904838735058312424 [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7), (13,
    8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)]
    178405961588244985132285746181186892047843328
    392318858461667547739736838950479151006397215279002157056 [(33530251, 16777216, [])] = true) :=
  ⟨by decide +kernel⟩

lemma balanced_40 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 40)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 40) → OMA.S_oeis_a352813.diff (2 * 40) S ≤ OMA.S_oeis_a352813.diff (2 * 40) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 40) ∧ T.card = 40 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 40 267524684928070357472131469437256855239421155344384000000000
    267524684929567367770850648884448625123423021957120000000000 78 139 156
    164938303243670276709736430795674114870617462
    565173434892428887538162829738107737121834630873829952334
    54409287753801865846927809394460753915545682315963575237887443253150192843760544564379648
    186437494778065087142427037504028368776785554983609803822541669590183650436836997968001236992000000000
    186437494779108351055905557345124614147796612200192941434300904413084541531669133567522242560000000000
    233257985402004760277166893362639510382328856 329876606487340553419472861591348229741234924
    1130346869784857775076325659476215474243669261747659904668
    178405961588244985132285746181186892047843328 [2, 4, 5, 6, 8, 10, 11, 12, 15, 16, 22, 28,
    29, 31, 32, 33, 35, 37, 38, 39, 41, 43, 44, 48, 49, 50, 52, 55, 59, 64, 65, 66, 68, 70, 73,
    74, 76, 77, 78, 79] [79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 74, 37, 62, 31, 58, 29, 69, 46,
    23, 76, 57, 38, 19, 68, 51, 34, 17, 78, 65, 52, 39, 26, 13, 77, 66, 55, 44, 33, 22, 11, 70,
    63, 56, 49, 42, 35, 28, 21, 14, 7, 80, 75, 60, 50, 45, 40, 30, 25, 20, 15, 10, 5, 72, 54,
    48, 36, 27, 24, 18, 12, 9, 6, 3, 64, 32, 16, 8, 4, 2] [(3, 2, 36), (7, 4, 12), (19, 16, 4),
    (53, 32, 1), (59, 32, 1), (61, 32, 1), (73, 64, 1), (79, 64, 1)] [(5, 4, 19), (11, 8, 7),
    (13, 8, 6), (17, 16, 4), (43, 32, 1), (47, 32, 1), (67, 64, 1), (71, 64, 1)] [(23, 16, 3),
    (29, 16, 2), (31, 16, 2), (37, 32, 2), (41, 32, 1)]
    [(565173434892428887538162829738107737121834630873829952334,
    784637716923335095479473677900958302012794430558004314112, [(1, 1, []), (16399, 16384, []),
    (1085703247, 1073741824, []), (17804447547553, 17592186044416, []), (33263, 32768, [])]),
    (556253597698994598856820857200470458334850935847373692578,
    784637716923335095479473677900958302012794430558004314112, [(545479937, 536870912, []),
    (1068911, 1048576, []), (17529071489, 17179869184, []), (1106427169, 1073741824, []),
    (1081621, 1048576, [])]), (547405449273241768546266972939593409686894664333364567033,
    784637716923335095479473677900958302012794430558004314112, [(17737502779, 17179869184, []),
    (529, 512, []), (574337017663, 549755813888, []), (35977959323, 34359738368, []), (1073,
    1024, [])]), (538870672770901017642545205412955756511886844102143264685,
    784637716923335095479473677900958302012794430558004314112, [(17596127, 16777216, []),
    (34481, 32768, []), (565453919, 536870912, []), (35691199, 33554432, []), (585299972401,
    549755813888, [])]), (530784532244851388233370198757797550371393115258194373280,
    784637716923335095479473677900958302012794430558004314112, [(34891, 32768, []), (572177509,
    536870912, []), (1160579333, 1073741824, []), (19032340481867, 17592186044416, []), (567617,
    524288, [])]), (520842678363053963687896043109888751300961194264804676382,
    784637716923335095479473677900958302012794430558004314112, [(35557, 32768, []), (18240449,
    16777216, []), (1142629, 1048576, []), (1151329, 1048576, []), (18880644271, 17179869184,
    [])]), (513727184327720058176721250971630143270611105883167332928,
    784637716923335095479473677900958302012794430558004314112, [(18457339, 16777216, []),
    (18588623, 16777216, []), (37438043, 33554432, []), (613946467157, 549755813888, []), (1147,
    1024,
    [190911994652833049253694225738671914863355083269926928605241977527956906401912131299517164566026156769280])]),
    (504104822914713855213993901837926352865958660611682408899,
    784637716923335095479473677900958302012794430558004314112, [(18809653, 16777216, []),
    (36859, 32768, []), (604450741, 536870912, []), (609053041, 536870912, []), (38152661,
    33554432, [])]), (494967456993722696039122343917660004136477956372179450586,
    784637716923335095479473677900958302012794430558004314112, [(1226040917, 1073741824, []),
    (599633, 524288, []), (9833381567, 8589934592, []), (19804724747, 17179869184, []),
    (1240619287, 1073741824, [])]), (488798646393452010843816501395120205078343464539528607424,
    784637716923335095479473677900958302012794430558004314112, [(37, 32, []), (606763, 524288,
    []), (1189, 1024, []), (19498411, 16777216, []), (1230731, 1048576, [])]),
    (481084192604535869281574795416623099100411620192323193581,
    784637716923335095479473677900958302012794430558004314112, [(20182757669, 17179869184, []),
    (39549707, 33554432, []), (648575645093, 549755813888, []), (19343, 16384, []), (317205857,
    268435456, [])]), (473865179615281448605903298629454831369055405426670477976,
    784637716923335095479473677900958302012794430558004314112, [(40019977, 33554432, []),
    (656287602823, 549755813888, []), (19573, 16384, []), (628981, 524288, []), (39401, 32768,
    [])]), (466476993389463987981424135534578835042146978274442958064,
    784637716923335095479473677900958302012794430558004314112, [(39701, 32768, []), (651056699,
    536870912, []), (1275797, 1048576, []), (20921795003, 17179869184, []), (10232447, 8388608,
    [])]), (462277159806488675417143114724219101604451314849721691781,
    784637716923335095479473677900958302012794430558004314112, [(640987, 524288, []), (1290967,
    1048576, []), (21170567833, 17179869184, []), (1271, 1024, []), (20843129, 16777216, [])]),
    (451486239348592744511321658589233201401851139653147059601,
    784637716923335095479473677900958302012794430558004314112, [(21001829, 16777216, []),
    (1315609, 1048576, []), (674896613, 536870912, []), (42277273, 33554432, []), (20677, 16384,
    [])]), (447421372062234786037008080791682759964988796225061448378,
    784637716923335095479473677900958302012794430558004314112, [(339082123, 268435456, []),
    (682921543, 536870912, []), (687779051, 536870912, []), (41, 32, []), (672359, 524288,
    [])]), (436381703493369537143912900983960845684589108708349863995,
    784637716923335095479473677900958302012794430558004314112, [(42439, 32768, []), (695957161,
    536870912, []), (1363783, 1048576, []), (22364677417, 17179869184, []), (667, 512, [])]),
    (433439454185289948973351578266942673716082896343028278116,
    784637716923335095479473677900958302012794430558004314112, [(10938133, 8388608, []),
    (45363513929, 34359738368, []), (22186421, 16777216, []), (363835117979, 274877906944, []),
    (21689, 16384, [])]), (422744775259201739108165622828212069256945699061213930746,
    784637716923335095479473677900958302012794430558004314112, [(1369, 1024, []), (22450231,
    16777216, []), (43993, 32768, []), (721441207, 536870912, []), (352843, 262144, [])]),
    (418938676074630362096785947718823560829034004082560283177,
    784637716923335095479473677900958302012794430558004314112, [(22103, 16384, []), (1463339159,
    1073741824, []), (23997298868441, 17592186044416, []), (715691, 524288, []), (11736616709,
    8589934592, [])]), (409159404409662174713385253096492588770427595310664522763,
    784637716923335095479473677900958302012794430558004314112, [(724201, 524288, []), (23272297,
    16777216, []), (1457837, 1048576, []), (713, 512, []), (11692487, 8388608, [])]),
    (401743011968722559876348456507492621600637935873027408795,
    784637716923335095479473677900958302012794430558004314112, [(47204489, 33554432, []),
    (774106415111, 549755813888, []), (378600539, 268435456, []), (23716519, 16777216, []),
    (762133543, 536870912, [])]), (393807878762309094495726276497720763178775537127047438240,
    784637716923335095479473677900958302012794430558004314112, [(47027, 32768, []), (771195773,
    536870912, []), (23, 16, []), (377177, 262144, []), (24971174681, 17179869184, [])]),
    (387947466292377248246879674962490273512374614453870380189,
    392318858461667547739736838950479151006397215279002157056, [(1564259101, 1073741824,
    [200185735705338402459692431702967082015857984925279658806656248247747461362109412127045530419200000000000000000]),
    (765049, 524288, []), (12546038551, 8589934592, []), (24584953, 16777216, []),
    (403168644247, 274877906944, [])]),
    (381549532065666379085386906709735561355498871187014946633,
    392318858461667547739736838950479151006397215279002157056, [(25447824887, 17179869184, []),
    (1517, 1024, []), (24877283, 16777216, []), (12167, 8192, []), (50459971, 33554432, [])]),
    (375480345447442629683180328130047296858857849906203468161,
    392318858461667547739736838950479151006397215279002157056, [(827493064429, 549755813888,
    []), (24679, 16384, []), (404710921, 268435456, []), (793063, 524288, []), (13005440137,
    8589934592, [])]), (369626109188614304738968565875056325063139531462420729551,
    392318858461667547739736838950479151006397215279002157056, [(820897577, 536870912, []),
    (13461899365223, 8796093022208, []), (802493, 524288, []), (808201, 524288, []), (1627741,
    1048576, [])]), (363746584652210047505580942875983318832018542096634609781,
    392318858461667547739736838950479151006397215279002157056, [(26693324659, 17179869184, []),
    (13055191, 8388608, []), (817811, 524288, []), (419530327, 268435456, []), (26280467,
    16777216, [])]), (358075293276470107715875798191460814904916421104220081752,
    392318858461667547739736838950479151006397215279002157056, [(26480567, 16777216, []),
    (434254818233, 274877906944, []), (26071, 16384, []), (427538329, 268435456, []),
    (861074989, 536870912, [])]), (351577391327466881223734705434756810370589494348820032047,
    392318858461667547739736838950479151006397215279002157056, [(53939969, 33554432, []),
    (26381, 16384, []), (432622019, 268435456, []), (847757, 524288, []), (13902367043,
    8589934592, [])]), (346568147745846304632378844374343926713265042732250816365,
    392318858461667547739736838950479151006397215279002157056, [(14008219943, 8589934592, []),
    (877511203, 536870912, []), (28198941091, 17179869184, []), (841, 512, []), (13791559,
    8388608, [])]), (340590597848483541185492995889920660046508572650419406045,
    392318858461667547739736838950479151006397215279002157056, [(1739999, 1048576, []),
    (28534243601, 17179869184, []), (851, 512, []), (13955549, 8388608, []), (27347, 16384,
    [])]), (338294208144616545540176841574199159973528114218948899993,
    392318858461667547739736838950479151006397215279002157056, [(448463453, 268435456, []),
    (28306813, 16777216, []), (464203426387, 274877906944, []), (909643261, 536870912, []),
    (14917239837139, 8796093022208, [])]),
    (333019753053999712950430684595183325818499035660106855923,
    392318858461667547739736838950479151006397215279002157056, [(444889, 262144, []), (27869,
    16384, []), (56129, 32768, []), (920459471, 536870912, []), (450179, 262144, [])]),
    (327722514140097278492046315275005436224355360649606746868,
    392318858461667547739736838950479151006397215279002157056, [(14466563, 8388608, []),
    (906223, 524288, []), (913123, 524288, []), (14974304077, 8589934592, []), (29343331,
    16777216, [])]), (322845544398963040664623565491127623311176876943339863554,
    392318858461667547739736838950479151006397215279002157056, [(481201285069, 274877906944,
    []), (899, 512, []), (14742701, 8388608, []), (29692241, 16777216, []), (29903437, 16777216,
    [])]), (316758511178379054268301570226427570382928149428277287280,
    392318858461667547739736838950479151006397215279002157056, [(29233, 16384, []), (479391967,
    268435456, []), (483042067, 268435456, []), (30259007, 16777216, []), (15522622099,
    8589934592, [])]), (312044701148216482285533651600263915651257842060721827544,
    392318858461667547739736838950479151006397215279002157056, [(972377279, 536870912, []), (29,
    16, []), (475571, 262144, []), (964627, 524288, []), (15818918173, 8589934592, [])]),
    (306859807704054708822417146156851708808461644758643622052,
    392318858461667547739736838950479151006397215279002157056, [(943, 512, []), (15464257,
    8388608, []), (976097, 524288, []), (16007014703, 8589934592, []), (31367009, 16777216,
    [])]), (302016799599029941266905916104603260516907401011511485260,
    392318858461667547739736838950479151006397215279002157056, [(514387580591, 274877906944,
    []), (15341, 8192, []), (961, 512, []), (1043360820367, 549755813888, []), (31117, 16384,
    [])]), (297307957390841940768300802986458348420351362263251456378,
    392318858461667547739736838950479151006397215279002157056, [(510287683, 268435456, []),
    (498847, 262144, []), (31487, 16384, []), (516355313, 268435456, []), (1011839, 524288,
    [])]), (292578774611560255602315106226334408625754044729901751345,
    392318858461667547739736838950479151006397215279002157056, [(16593147761, 8589934592, []),
    (31, 16, []), (508369, 262144, []), (33656800657, 17179869184, []), (551937873974143,
    281474976710656, [])]), (288017083722378130119291402893131525032215382192524848366,
    392318858461667547739736838950479151006397215279002157056, [(16460893, 8388608, []),
    (1031153, 524288, []), (33136241, 16777216, []), (16656623, 8388608, []), (535262831,
    268435456, [])]), (282790510415571187071264871762739173558952419367529156212,
    392318858461667547739736838950479151006397215279002157056, [(33530251, 16777216, [])])]
    (by decide +kernel) ?_ S hS hopt
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨window_40_0.down, window_40_1.down, window_40_2.down, window_40_3.down, window_40_4.down,
    window_40_5.down, window_40_6.down, window_40_7.down, window_40_8.down, window_40_9.down,
    window_40_10.down, window_40_11.down, window_40_12.down, window_40_13.down,
    window_40_14.down, window_40_15.down, window_40_16.down, window_40_17.down,
    window_40_18.down, window_40_19.down, window_40_20.down, window_40_21.down,
    window_40_22.down, window_40_23.down, window_40_24.down, window_40_25.down,
    window_40_26.down, window_40_27.down, window_40_28.down, window_40_29.down,
    window_40_30.down, window_40_31.down, window_40_32.down, window_40_33.down,
    window_40_34.down, window_40_35.down, window_40_36.down, window_40_37.down,
    window_40_38.down, window_40_39.down, window_40_40.down, window_40_41.down,
    window_40_42.down, window_40_43.down⟩

end OctaveSplit

theorem OMA.solution : OMA.R_oeis_a352813_R2_H2_R1_H4_R1.H2 := by
  intro n hn hn2 S hS hopt _
  obtain rfl : n = 40 := by omega
  exact OctaveSplit.balanced_40 S hS hopt
