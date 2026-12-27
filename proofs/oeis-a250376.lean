import OMAStatements.S_oeis_a250376


/-!
A250376: arrays x of length 9 with entries 0..n, where every window of 7 consecutive terms has 3 terms whose
maximum is the minimum of the other 4. Only the level sets, the positions where x is below v, matter: such a
split exists exactly when some level set has fewer than 3 positions in the window and the next one more than
3 (ord). So the arrays are counted by chains of sets of positions (F, card_Y), one step for each value. The count
is linear in the previous one, so the recurrence only needs a finite check at the start of the chain (rec), and
the generating function follows from it.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a250376 PowerSeries

/-- Sum of g (2 ^ k * u + s) over all k-bit numbers s whose bits are contained in those of t. -/
private noncomputable def z (g : ℕ → ℕ) (t k : ℕ) : ℕ → ℕ :=
  k.rec g fun k f u => Nat.add (f (Nat.mul 2 u)) (bif t.testBit k then f (Nat.succ (Nat.mul 2 u)) else 0)

private theorem z_eq (g : ℕ → ℕ) (t k u : ℕ) :
    z g t k u = ∑ s ∈ Finset.range (2 ^ k), if ∀ i < k, s.testBit i → t.testBit i then g (2 ^ k * u + s) else 0 := by
  induction k generalizing u with
  | zero => simp [z]
  | succ k ih =>
    rw [show z g t (k + 1) u = z g t k (2 * u) + bif t.testBit k then z g t k (2 * u + 1) else 0 from rfl, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs := Finset.mem_range.1 hs
      simp only [Nat.forall_lt_succ_right]
      simp [Nat.testBit_lt_two_pow hs, show (2 ^ k + 2 ^ k) * u = 2 ^ k * (2 * u) by ring]
    · cases h : t.testBit k
      · refine (Finset.sum_eq_zero fun s hs => if_neg fun q => ?_).symm
        have := q k (by omega)
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Finset.mem_range.1 hs), h] at this
        simp at this
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [show (2 ^ k + 2 ^ k) * u + (2 ^ k + s) = 2 ^ k * (2 * u + 1) + s by ring]
        refine if_congr ?_ rfl rfl
        rw [Nat.forall_lt_succ_right, h]
        simp only [implies_true, and_true]
        exact forall₂_congr fun i hi => by rw [Nat.testBit_two_pow_add_gt hi]

/-- How many of the 7 positions of window i lie in the set s (a set of positions is a number, read in binary). -/
private def c (i s : ℕ) : ℕ := (Finset.univ.filter fun t : Fin 7 => s.testBit (i + t)).card

/-- The condition on two consecutive level sets. -/
private def ok (s t : ℕ) : Prop := ∀ i < 3, c i s ≠ 3

private instance (s t : ℕ) : Decidable (ok s t) := by
  unfold ok
  infer_instance

/-- Zero exactly when the condition holds. -/
private def w (s t : ℕ) : ℕ := (Finset.univ.filter fun i : Fin 3 => c i s = 3).card

private theorem w_eq (s t : ℕ) : w s t = 0 ↔ ok s t := by
  simp [w, ok, Finset.filter_eq_empty_iff, Fin.forall_iff]

/-- The number of chains of n + 1 level sets that end in t. -/
private noncomputable def F (n : ℕ) : ℕ → ℕ :=
  n.rec (fun t => if t = 0 then 1 else 0) fun _ f t => z (fun s => Nat.mul (f s) (Nat.sub 1 (w s t))) t 9 0

private theorem F_succ (k : ℕ) (hk : k = 9) (n t : ℕ) : F (n + 1) t =
    ∑ s ∈ Finset.range (2 ^ k), if ∀ i < k, s.testBit i → t.testBit i then if ok s t then F n s else 0 else 0 := by
  subst hk
  have e (s) : F n s * (1 - w s t) = if ok s t then F n s else 0 := by
    split_ifs with h
    · simp [(w_eq s t).2 h]
    · rw [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 fun g => h ((w_eq s t).1 g)), mul_zero]
  rw [show F (n + 1) t = z (fun s => F n s * (1 - w s t)) t 9 0 from rfl, z_eq]
  simp only [e, mul_zero, zero_add]

/-- The positions where x is below v. -/
private def lev (x : Fin 9 → ℕ) (v : ℕ) : ℕ := Nat.ofBits fun k => decide (x k < v)

private theorem lev_bit (x : Fin 9 → ℕ) (v : ℕ) (k : Fin 9) : (lev x v).testBit k = decide (x k < v) :=
  Nat.testBit_ofBits_lt _ _ k.2

private theorem ext {s t : ℕ} (hs : s < 2 ^ 9) (ht : t < 2 ^ 9) (h : ∀ k : Fin 9, s.testBit k = t.testBit k) : s = t :=
  Nat.eq_of_testBit_eq fun i => if hi : i < 9 then h ⟨i, hi⟩ else by
    have := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (hs.trans_le this), Nat.testBit_lt_two_pow (ht.trans_le this)]

/-- The arrays with values below n on t and equal to n elsewhere whose level sets satisfy the condition. -/
private def Y (n t : ℕ) : Finset (Fin 9 → ℕ) :=
  (Fintype.piFinset fun k : Fin 9 => if t.testBit k then Finset.range n else {n}).filter fun x => ∀ v < n, ok (lev x v) (lev x (v + 1))

private theorem mem (n t : ℕ) (x : Fin 9 → ℕ) : x ∈ Y n t ↔ (∀ k : Fin 9, if t.testBit k then x k < n else x k = n) ∧
    ∀ v < n, ok (lev x v) (lev x (v + 1)) := by
  rw [Y, Finset.mem_filter, Fintype.mem_piFinset]
  exact and_congr_left fun _ => forall_congr' fun k => by split_ifs <;> simp

private theorem lt (x : Fin 9 → ℕ) (v : ℕ) : lev x v < 2 ^ 9 := Nat.ofBits_lt_two_pow _

private theorem up {a b : Bool} {y n : ℕ} (h : b = true → a = true) (hy : if b then y < n else y = n) :
    min (if a then y else n + 1) n = min y n ∧ decide ((if a then y else n + 1) < n) = b ∧
      (if a then (if a then y else n + 1) < n + 1 else (if a then y else n + 1) = n + 1) ∧ decide ((if a then y else n + 1) < n + 1) = a := by
  cases a <;> cases b <;> simp at * <;> omega

private theorem down {a : Bool} {x n : ℕ} (h : if a then x < n + 1 else x = n + 1) :
    (if decide (x < n) then min x n < n else min x n = n) ∧ (if a then min x n else n + 1) = x := by
  cases a <;> simp at * <;> omega

private theorem key {x y : Fin 9 → ℕ} {n v : ℕ} (e : ∀ k, min (x k) n = min (y k) n) (hv : v ≤ n) : lev x v = lev y v := by
  refine ext (lt _ _) (lt _ _) fun k => ?_
  rw [lev_bit, lev_bit, decide_eq_decide]
  have := e k
  omega

private theorem top {n t : ℕ} (ht : t < 2 ^ 9) {x : Fin 9 → ℕ} (hx : x ∈ Y (n + 1) t) : lev x (n + 1) = t := ext (lt _ _) ht fun k => by
  have := ((mem _ _ _).1 hx).1 k
  rw [lev_bit]
  cases h : t.testBit k <;> rw [h] at this <;> simp at * <;> omega

private theorem fib {n s t : ℕ} (hs : s < 2 ^ 9) (ht : t < 2 ^ 9) (h : ∀ k < 9, s.testBit k → t.testBit k) (o : ok s t) :
    ((Y (n + 1) t).filter fun x => lev x n = s).card = (Y n s).card := by
  refine Finset.card_nbij' (fun x k => min (x k) n) (fun y k => if t.testBit k then y k else n + 1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨g, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    have hx := (mem _ _ _).1 g
    refine (mem _ _ _).2 ⟨fun k => ?_, fun v hv => ?_⟩
    · rw [lev_bit]
      exact (down (hx.1 k)).1
    · rw [key (y := x) (n := n) (by simp) hv.le, key (y := x) (n := n) (by simp) hv]
      exact hx.2 v (by omega)
  · intro y hy
    have hy := (mem _ _ _).1 (Finset.mem_coe.1 hy)
    have e (k : Fin 9) := up (h k k.2) (hy.1 k)
    have l : lev (fun k => if t.testBit k then y k else n + 1) n = s := ext (lt _ _) hs fun k => (lev_bit _ _ _).trans (e k).2.1
    have u : lev (fun k => if t.testBit k then y k else n + 1) (n + 1) = t := ext (lt _ _) ht fun k => (lev_bit _ _ _).trans (e k).2.2.2
    refine Finset.mem_filter.2 ⟨(mem _ _ _).2 ⟨fun k => (e k).2.2.1, fun v hv => ?_⟩, l⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [key (y := y) (fun k => (e k).1) hv.le, key (y := y) (fun k => (e k).1) hv]
      exact hy.2 v hv
    · rwa [l, u]
  · intro x hx
    have hx := (mem _ _ _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    exact funext fun k => (down (hx.1 k)).2
  · intro y hy
    have hy := (mem _ _ _).1 (Finset.mem_coe.1 hy)
    refine funext fun k => (up (h k k.2) (hy.1 k)).1.trans (min_eq_left ?_)
    have := hy.1 k
    split_ifs at this <;> omega

private theorem card_Y (n t : ℕ) (ht : t < 2 ^ 9) : (Y n t).card = F n t := by
  induction n generalizing t with
  | zero =>
    change _ = if t = 0 then 1 else 0
    split_ifs with h
    · refine Finset.card_eq_one.2 ⟨0, Finset.ext fun x => ?_⟩
      simp [mem, h, funext_iff]
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => h (ext ht (by norm_num) fun k => ?_))
      have := ((mem _ _ _).1 hx).1 k
      by_contra e
      simp_all
  | succ n ih =>
    rw [F_succ _ rfl, Finset.card_eq_sum_card_fiberwise (f := fun x => lev x n) (t := Finset.range (2 ^ 9)) fun x _ => by simpa using lt x n]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    split_ifs with h o
    · rw [fib hs ht h o, ih s hs]
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx e => o ?_)
      rw [← e, ← top ht hx]
      exact ((mem _ _ _).1 hx).2 n (by omega)
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx e => h fun i hi q => ?_)
      rw [← e, lev_bit x n ⟨i, hi⟩] at q
      rw [← top ht hx, lev_bit x _ ⟨i, hi⟩]
      simp at *
      omega

/-- The order statistic behind the window condition. -/
private theorem ord (f : Fin 7 → ℕ) (v : ℕ) : (∃ S ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3, (∀ t ∈ S, f t ≤ v) ∧ (∃ t ∈ S, f t = v) ∧
    (∀ t ∉ S, v ≤ f t) ∧ ∃ t ∉ S, f t = v) ↔ (Finset.univ.filter (f · < v)).card < 3 ∧ 3 < (Finset.univ.filter (f · < v + 1)).card := by
  constructor
  · rintro ⟨S, hS, h1, ⟨a, ha, ea⟩, h2, b, hb, eb⟩
    rw [← (Finset.mem_powersetCard.1 hS).2]
    refine ⟨Finset.card_lt_card ⟨fun t ht => ?_, fun h => ?_⟩, Finset.card_lt_card ⟨fun t ht => ?_, fun h => hb (h ?_)⟩⟩
    · by_contra g
      have := h2 t g
      simp at ht
      omega
    · have := h ha
      simp at this
      omega
    · simpa [Nat.lt_succ_iff] using h1 t ht
    · simp [eb]
  · rintro ⟨h1, h2⟩
    obtain ⟨S, a, b, e⟩ := Finset.exists_subsuperset_card_eq
      (Finset.monotone_filter_right _ fun t _ (h : f t < v) => show f t < v + 1 by omega) h1.le h2.le
    have b' (t) (ht : t ∈ S) : f t ≤ v := by simpa [Nat.lt_succ_iff] using b ht
    have a' (t) (ht : t ∉ S) : v ≤ f t := by
      by_contra g
      exact ht (a (by simpa using g))
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, e⟩, b', ?_, a', ?_⟩
    · by_contra! g
      exact absurd (Finset.card_le_card (s := S) (t := Finset.univ.filter (f · < v)) fun t ht => by simpa using lt_of_le_of_ne (b' t ht) (g t ht)) (by omega)
    · by_contra! g
      refine absurd (Finset.card_le_card (s := Finset.univ.filter (f · < v + 1)) (t := S) fun t ht => ?_) (e ▸ h2).not_ge
      by_contra q
      have := a' t q
      have := g t q
      simp at ht
      omega

private theorem good_iff (n : ℕ) (x : Fin 9 → Fin (n + 1)) :
    good x = true ↔ ∀ v < n + 1, ok (lev (fun k => x k) v) (lev (fun k => x k) (v + 1)) := by
  have cc (i v) (hi : i < 3) : c i (lev (fun k => x k) v) = (Finset.univ.filter fun t : Fin 7 => get x (i + t) < v).card := by
    refine congrArg _ (Finset.filter_congr fun t _ => ?_)
    have h : i + t < 9 := by omega
    rw [OMA.S_oeis_a250376.get, dif_pos h, lev_bit _ v ⟨i + t, h⟩, decide_eq_true_iff]
  have w (i) (hi : i < 3) : (∃ S ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3, ∃ v < n + 1, (∀ t ∈ S, get x (i + t) ≤ v) ∧
      (∃ t ∈ S, get x (i + t) = v) ∧ (∀ t ∉ S, v ≤ get x (i + t)) ∧ (∃ t ∉ S, get x (i + t) = v)) ↔
      ∃ v < n + 1, c i (lev (fun k => x k) v) < 3 ∧ 3 < c i (lev (fun k => x k) (v + 1)) := by
    simp only [cc i _ hi, ← ord]
    exact ⟨fun ⟨S, h, v, hv, r⟩ => ⟨v, hv, S, h, r⟩, fun ⟨v, hv, S, h, r⟩ => ⟨S, h, v, hv, r⟩⟩
  have mono (i) : Monotone fun v => c i (lev (fun k => x k) v) := fun u v h => Finset.card_le_card fun t ht => by
    rw [Finset.mem_filter] at *
    refine ⟨ht.1, ?_⟩
    have g : i + (t : ℕ) < 9 := by
      by_contra g
      rw [lev, Nat.testBit_ofBits_ge _ _ (not_lt.1 g)] at ht
      simp at ht
    rw [lev_bit _ _ ⟨_, g⟩] at *
    simp at *
    omega
  have e0 (i) : c i (lev (fun k => (x k : ℕ)) 0) = 0 := by simp [c, lev, Nat.testBit_ofBits]
  have e1 (i) (hi : i < 3) : c i (lev (fun k => (x k : ℕ)) (n + 1)) = 7 := by
    rw [cc i _ hi, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro t _
    rw [OMA.S_oeis_a250376.get]
    split_ifs <;> omega
  simp only [good, decide_eq_true_iff, ok]
  constructor
  · intro h v hv i hi
    obtain ⟨u, -, h1, h2⟩ := (w i hi).1 (h i hi)
    rcases le_or_gt v u with g | g
    · exact ((mono i g).trans_lt h1).ne
    · exact (h2.trans_le (mono i g)).ne'
  · intro h i hi
    refine (w i hi).2 ?_
    have ex : ∃ v, 3 ≤ c i (lev (fun k => (x k : ℕ)) v) := ⟨n + 1, by rw [e1 i hi]; norm_num⟩
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun q => by
      have := Nat.find_spec ex
      rw [q, e0] at this
      omega
    have h1 := Nat.find_min ex (m := u) (by omega)
    have h2 := Nat.find_spec ex
    have h3 : Nat.find ex ≤ n + 1 := Nat.find_min' ex (by rw [e1 i hi]; norm_num)
    rw [hu] at h2 h3
    refine ⟨u, by omega, by omega, lt_of_le_of_ne h2 fun q => ?_⟩
    rcases Nat.lt_or_ge (u + 1) (n + 1) with g | g
    · exact h _ g i hi q.symm
    · rw [show u + 1 = n + 1 by omega, e1 i hi] at q
      omega

private theorem full : ∀ k : Fin 9, (511 : ℕ).testBit k = true := by decide

private theorem a_eq (n : ℕ) : a n = F (n + 1) 511 := by
  rw [← card_Y _ _ (by norm_num), a]
  norm_cast
  refine Finset.card_nbij (fun x k => (x k : ℕ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem]
    refine ⟨fun k => ?_, (good_iff n x).1 (by simpa using hx)⟩
    rw [if_pos (full k)]
    exact (x k).2
  · intro x _ y _ h
    funext k
    exact Fin.ext (congrFun h k)
  · intro y hy
    have hy := (mem _ _ _).1 hy
    have l (k : Fin 9) : y k < n + 1 := by
      have := hy.1 k
      rwa [if_pos (full k)] at this
    exact ⟨fun k => ⟨y k, l k⟩, by simpa [good_iff] using hy.2, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem rec (n t : ℕ) (ht : t < 2 ^ 9) : (F (n + 10) t - 9 * F (n + 9) t + 36 * F (n + 8) t - 84 * F (n + 7) t + 126 * F (n + 6) t - 126 * F (n + 5) t + 84 * F (n + 4) t - 36 * F (n + 3) t + 9 * F (n + 2) t - F (n + 1) t : ℤ) = 0 := by
  induction n generalizing t with
  | zero => revert t; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1, F_succ _ rfl _ t, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    split_ifs
    · exact ih s (Finset.mem_range.1 hs)
    all_goals simp

private def v : List ℤ := [0, 252, 7168, 69984, 396745, 1616636, 5272892, 14647808, 36038649, 80620540]

private theorem v_eq : ∀ n < 10, 0 < n → (F (n + 1) 511 : ℤ) = v[n]! := by decide +kernel

private theorem a_rec (m : ℕ) : a (m + 10) = 9 * a (m + 9) - 36 * a (m + 8) + 84 * a (m + 7) - 126 * a (m + 6) + 126 * a (m + 5) - 84 * a (m + 4) + 36 * a (m + 3) - 9 * a (m + 2) + a (m + 1) := by
  have := rec (m + 1) 511 (by norm_num)
  simp only [a_eq, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (-X ^ 9 + 9 * X ^ 8 - 36 * X ^ 7 + 84 * X ^ 6 - 126 * X ^ 5 + 126 * X ^ 4 - 84 * X ^ 3 + 36 * X ^ 2 - 9 * X + 1) = X ^ 9 - 9 * X ^ 8 + 80 * X ^ 7 - 1252 * X ^ 6 - 5005 * X ^ 5 + 3769 * X ^ 4 + 14544 * X ^ 3 + 4900 * X ^ 2 + 252 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, neg_mul, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 10
  · have w (k) (hk : k < 10) : (if k < 1 then 0 else (a k : ℚ)) = ((v[k]! : ℤ) : ℚ) := by
      split_ifs with g
      · rw [show k = 0 by omega]; rfl
      · exact congrArg _ ((a_eq k).trans (v_eq k hk (by omega)))
    simp only [w _ h, w _ ((Nat.sub_le n _).trans_lt h)]
    clear w
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [a_rec m] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a250376.main := by
  refine ⟨?_, ?_⟩
  · linear_combination gf
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast a_rec m
