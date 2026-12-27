import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H1_R1

/- Proof of H3: clear denominators in the scaled feasibility system so that the scale D enters
only the right-hand side and the integer matrix coefficients satisfy the required bit-size bound. -/

namespace Arxiv261008796H3Proof

open ComplexityTheory Arxiv.«2610.08796» Finset
open scoped Classical

/- Bitstring encoding length bounds -/

private lemma encodePosNum_lt (p : PosNum) :
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one =>
    simp [Computability.encodePosNum]
  | bit0 n ih =>
    rw [PosNum.cast_bit0]
    simp only [Computability.encodePosNum, List.length_cons, pow_succ]
    omega
  | bit1 n ih =>
    rw [PosNum.cast_bit1]
    simp only [Computability.encodePosNum, List.length_cons, pow_succ]
    omega

private lemma encodeNum_lt (m : Num) :
    (m : ℕ) < 2 ^ (Computability.encodeNum m).length := by
  cases m with
  | zero => simp [Computability.encodeNum]
  | pos p => simpa [Computability.encodeNum] using encodePosNum_lt p

private lemma nat_lt_two_pow_bitEncode (n : ℕ) :
    n < 2 ^ (BitstringEncoding.bitEncode n).length := by
  have h := encodeNum_lt (n : Num)
  rw [Num.to_of_nat] at h
  exact h

private lemma bitEncode_fst_le {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) :
    (BitstringEncoding.bitEncode p.1).length ≤ (BitstringEncoding.bitEncode p).length := by
  change (BitstringEncoding.bitEncode p.1).length ≤
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
      BitstringEncoding.bitEncode p.2).length
  rw [List.length_append, BitstringEncoding.length_delimit]
  omega

private lemma bitEncode_snd_le {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) :
    (BitstringEncoding.bitEncode p.2).length ≤ (BitstringEncoding.bitEncode p).length := by
  change (BitstringEncoding.bitEncode p.2).length ≤
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
      BitstringEncoding.bitEncode p.2).length
  rw [List.length_append]
  omega

private lemma list_length_le_bitEncode {α : Type*} [BitstringEncoding α] (l : List α) :
    l.length ≤ (BitstringEncoding.bitEncode l).length := by
  change l.length ≤
    (((l.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length
  simpa using BitstringEncoding.length_le_length_flatten_delimit
    (l.map BitstringEncoding.bitEncode)

private lemma bitEncode_mem_le {α : Type*} [BitstringEncoding α] {a : α} {l : List α}
    (ha : a ∈ l) :
    (BitstringEncoding.bitEncode a).length ≤ (BitstringEncoding.bitEncode l).length := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    change (BitstringEncoding.bitEncode a).length ≤
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode b) ++
        (((t.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten)).length
    rw [List.length_append, BitstringEncoding.length_delimit]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have h := ih ht
      change (BitstringEncoding.bitEncode a).length ≤
        (((t.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length at h
      omega

private lemma int_natAbs_lt_two_pow_bitEncode (z : ℤ) :
    z.natAbs < 2 ^ (BitstringEncoding.bitEncode z).length := by
  have h1 : (BitstringEncoding.bitEncode z.toNat).length ≤
      (BitstringEncoding.bitEncode z).length :=
    bitEncode_fst_le (z.toNat, (-z).toNat)
  have h2 : (BitstringEncoding.bitEncode (-z).toNat).length ≤
      (BitstringEncoding.bitEncode z).length :=
    bitEncode_snd_le (z.toNat, (-z).toNat)
  by_cases hz : 0 ≤ z
  · have habs : z.natAbs = z.toNat := by omega
    rw [habs]
    exact (nat_lt_two_pow_bitEncode z.toNat).trans_le (Nat.pow_le_pow_right (by norm_num) h1)
  · have habs : z.natAbs = (-z).toNat := by omega
    rw [habs]
    exact (nat_lt_two_pow_bitEncode (-z).toNat).trans_le (Nat.pow_le_pow_right (by norm_num) h2)

private lemma rat_num_le_two_pow_bitEncode (q : ℚ) :
    q.num.natAbs ≤ 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 : (BitstringEncoding.bitEncode q.num).length ≤ (BitstringEncoding.bitEncode q).length :=
    bitEncode_fst_le (q.num, q.den)
  exact (int_natAbs_lt_two_pow_bitEncode q.num).le.trans (Nat.pow_le_pow_right (by norm_num) h1)

private lemma rat_den_le_two_pow_bitEncode (q : ℚ) :
    q.den ≤ 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h2 : (BitstringEncoding.bitEncode q.den).length ≤ (BitstringEncoding.bitEncode q).length :=
    bitEncode_snd_le (q.num, q.den)
  exact (nat_lt_two_pow_bitEncode q.den).le.trans (Nat.pow_le_pow_right (by norm_num) h2)

private lemma numTargets_le_bitEncode (g : GameInput) :
    g.numTargets ≤ (BitstringEncoding.bitEncode g).length :=
  (list_length_le_bitEncode g.2.1).trans ((bitEncode_fst_le g.2).trans (bitEncode_snd_le g))

private lemma numTypes_le_bitEncode (g : GameInput) :
    g.numTypes ≤ (BitstringEncoding.bitEncode g).length :=
  (list_length_le_bitEncode g.2.2).trans ((bitEncode_snd_le g.2).trans (bitEncode_snd_le g))

private lemma defenderPayoff_bitEncode_le (g : GameInput) (t : Fin g.numTargets) :
    (BitstringEncoding.bitEncode (g.defenderPayoff t)).length ≤
      (BitstringEncoding.bitEncode g).length :=
  (bitEncode_mem_le (List.get_mem g.2.1 t)).trans
    ((bitEncode_fst_le g.2).trans (bitEncode_snd_le g))

private lemma prior_bitEncode_le (g : GameInput) (i : Fin g.numTypes) :
    (BitstringEncoding.bitEncode (g.prior i)).length ≤
      (BitstringEncoding.bitEncode g).length :=
  (bitEncode_fst_le (g.2.2.get i)).trans
    ((bitEncode_mem_le (List.get_mem g.2.2 i)).trans
      ((bitEncode_snd_le g.2).trans (bitEncode_snd_le g)))

private lemma attackerPayoff_bitEncode_le (g : GameInput) (hg : g.Valid)
    (i : Fin g.numTypes) (t : Fin g.numTargets) :
    (BitstringEncoding.bitEncode (g.attackerPayoff i t)).length ≤
      (BitstringEncoding.bitEncode g).length := by
  have hlen : (g.attackerPayoffs i).length = g.numTargets := (hg.2.2.2.2 i).2.1
  have hlt : t.val < (g.attackerPayoffs i).length := hlen.symm ▸ t.isLt
  have hmem : g.attackerPayoff i t ∈ g.attackerPayoffs i := by
    unfold GameInput.attackerPayoff
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact (bitEncode_mem_le hmem).trans
    ((bitEncode_snd_le (g.2.2.get i)).trans
      ((bitEncode_mem_le (List.get_mem g.2.2 i)).trans
        ((bitEncode_snd_le g.2).trans (bitEncode_snd_le g))))

private lemma rat_bounds_of_le {q : ℚ} {L : ℕ}
    (h : (BitstringEncoding.bitEncode q).length ≤ L) :
    q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L :=
  ⟨(rat_num_le_two_pow_bitEncode q).trans (Nat.pow_le_pow_right (by norm_num) h),
   (rat_den_le_two_pow_bitEncode q).trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma pair_rat_bounds_of_le {p : PayoffPair} {L : ℕ}
    (h : (BitstringEncoding.bitEncode p).length ≤ L) :
    p.1.num.natAbs ≤ 2 ^ L ∧ p.1.den ≤ 2 ^ L ∧ p.2.num.natAbs ≤ 2 ^ L ∧ p.2.den ≤ 2 ^ L := by
  have h1 := rat_bounds_of_le ((bitEncode_fst_le p).trans h)
  have h2 := rat_bounds_of_le ((bitEncode_snd_le p).trans h)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/- Denominator clearing and list/arithmetic utilities -/

private def mulClear (Q : ℕ) (r : ℚ) : ℤ :=
  r.num * ((Q / r.den : ℕ) : ℤ)

private lemma mulClear_cast {Q : ℕ} {r : ℚ} (h : r.den ∣ Q) :
    (mulClear Q r : ℚ) = (Q : ℚ) * r := by
  unfold mulClear
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hden]
  calc
    (r.num : ℚ) * ((Q : ℚ) / (r.den : ℚ))
        = (Q : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by ring
    _ = (Q : ℚ) * r := by rw [Rat.num_div_den]

private lemma mulClear_abs_le (Q : ℕ) (r : ℚ) :
    |mulClear Q r| ≤ ((r.num.natAbs * Q : ℕ) : ℤ) := by
  unfold mulClear
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _), Nat.cast_mul, ← Int.abs_eq_natAbs]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self Q r.den)) (abs_nonneg _)

private lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private lemma factorial_le_two_pow_sq (m : ℕ) : m.factorial ≤ 2 ^ (m * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    have h1 : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
    have h2 : (m + 1) * m.factorial ≤ 2 ^ (m + 1) * 2 ^ (m * m) := Nat.mul_le_mul h1 ih
    rw [← pow_add] at h2
    have hexp : m + 1 + m * m ≤ (m + 1) * (m + 1) := by nlinarith
    exact h2.trans (Nat.pow_le_pow_right (by norm_num) hexp)

/- Linear row representation over `Idx g` -/

private abbrev Idx (g : GameInput) :=
  Option (Fin g.numTargets ⊕ (Fin g.numTypes × Fin g.numTargets))

private abbrev jS {g : GameInput} : Idx g := none
private abbrev jX {g : GameInput} (t : Fin g.numTargets) : Idx g := some (.inl t)
private abbrev jY {g : GameInput} (i : Fin g.numTypes) (t : Fin g.numTargets) : Idx g :=
  some (.inr (i, t))

private def basis {J : Type*} [DecidableEq J] (j : J) : J → ℤ :=
  fun j' => if j' = j then 1 else 0

private def dotQ {J : Type*} [Fintype J] (r : J → ℤ) (z : J → ℚ) : ℚ :=
  ∑ j : J, (r j : ℚ) * z j

private lemma dotQ_basis {J : Type*} [Fintype J] [DecidableEq J] (j : J) (z : J → ℚ) :
    dotQ (basis j) z = z j := by
  unfold dotQ basis
  simp

private lemma dotQ_neg {J : Type*} [Fintype J] (r : J → ℤ) (z : J → ℚ) :
    dotQ (fun j => -r j) z = -dotQ r z := by
  unfold dotQ
  simp [Finset.sum_neg_distrib]

private lemma dotQ_add {J : Type*} [Fintype J] (r₁ r₂ : J → ℤ) (z : J → ℚ) :
    dotQ (fun j => r₁ j + r₂ j) z = dotQ r₁ z + dotQ r₂ z := by
  unfold dotQ
  simp [add_mul, Finset.sum_add_distrib]

private lemma dotQ_sub {J : Type*} [Fintype J] (r₁ r₂ : J → ℤ) (z : J → ℚ) :
    dotQ (fun j => r₁ j - r₂ j) z = dotQ r₁ z - dotQ r₂ z := by
  unfold dotQ
  simp [sub_mul, Finset.sum_sub_distrib]

private lemma dotQ_smul {J : Type*} [Fintype J] (c : ℤ) (r : J → ℤ) (z : J → ℚ) :
    dotQ (fun j => c * r j) z = (c : ℚ) * dotQ r z := by
  unfold dotQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma dotQ_sum {ι J : Type*} [Fintype J] (s : Finset ι) (f : ι → J → ℤ) (z : J → ℚ) :
    dotQ (fun j => ∑ i ∈ s, f i j) z = ∑ i ∈ s, dotQ (f i) z := by
  unfold dotQ
  calc
    ∑ j : J, ((∑ i ∈ s, f i j : ℤ) : ℚ) * z j
        = ∑ j : J, ∑ i ∈ s, (f i j : ℚ) * z j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Int.cast_sum, Finset.sum_mul]
    _ = ∑ i ∈ s, ∑ j : J, (f i j : ℚ) * z j := Finset.sum_comm

private lemma basis_abs_le {J : Type*} [DecidableEq J] (j j' : J) :
    |basis j j'| ≤ 1 := by
  unfold basis
  split_ifs <;> norm_num

private lemma mul_basis_abs_le {J : Type*} [DecidableEq J] (c : ℤ) (j j' : J) :
    |c * basis j j'| ≤ |c| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg c) (basis_abs_le j j')

/- Construction of the constraint rows -/

private def rX (g : GameInput) : Idx g → ℤ :=
  fun j => ∑ t : Fin g.numTargets, basis (jX t) j

private def rY (g : GameInput) (i : Fin g.numTypes) : Idx g → ℤ :=
  fun j => ∑ t : Fin g.numTargets, basis (jY i t) j

private def rowE (g : GameInput) (d : ℕ) (i : Fin g.numTypes)
    (t u : Fin g.numTargets) : (Idx g → ℤ) × ℤ :=
  let a_u := (g.attackerPayoff i u).1
  let b_u := (g.attackerPayoff i u).2
  let a_t := (g.attackerPayoff i t).1
  let b_t := (g.attackerPayoff i t).2
  let Q := a_u.den * b_u.den * a_t.den * b_t.den
  let c_u := mulClear Q b_u - mulClear Q a_u
  let c_t := mulClear Q b_t - mulClear Q a_t
  let c_0 := mulClear Q a_u - mulClear Q a_t
  (fun j => c_u * basis (jX u) j - c_t * basis (jX t) j - (Q : ℤ) * basis jS j,
    -(d : ℤ) * c_0)

private def rowDef (g : GameInput) (t u : Fin g.numTargets) : (Idx g → ℤ) × ℤ :=
  let Q_p := ∏ i : Fin g.numTypes, (g.prior i).den
  let du1 := (g.defenderPayoff u).1
  let du2 := (g.defenderPayoff u).2
  let dt1 := (g.defenderPayoff t).1
  let dt2 := (g.defenderPayoff t).2
  let Q_d := du1.den * du2.den * dt1.den * dt2.den
  let Q := Q_p * Q_d
  let d_u := mulClear Q_d du2 - mulClear Q_d du1
  let d_t := mulClear Q_d dt2 - mulClear Q_d dt1
  (fun j =>
    (∑ i : Fin g.numTypes, (mulClear Q_p (g.prior i) * d_u) * basis (jY i u) j) -
    (∑ i : Fin g.numTypes, (mulClear Q_p (g.prior i) * d_t) * basis (jY i t) j) -
    (Q : ℤ) * basis jS j, 0)

private def rowsS (g : GameInput) (d : ℕ) : List ((Idx g → ℤ) × ℤ) :=
  [(fun j => -basis jS j, 0), (basis jS, (d : ℤ))]

private def rowsX (g : GameInput) (d : ℕ) : List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTargets).flatMap fun t =>
    [(fun j => -basis (jX t) j, 0), (basis (jX t), (d : ℤ))]

private def rowsY (g : GameInput) (d : ℕ) : List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTypes).flatMap fun i =>
    (List.finRange g.numTargets).flatMap fun t =>
      [(fun j => -basis (jY i t) j, 0), (basis (jY i t), (d : ℤ))]

private def rowsSumX (g : GameInput) (d : ℕ) : List ((Idx g → ℤ) × ℤ) :=
  [(rX g, (d : ℤ) * (g.1 : ℤ)), (fun j => -rX g j, -((d : ℤ) * (g.1 : ℤ)))]

private def rowsSumY (g : GameInput) (d : ℕ) : List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTypes).flatMap fun i =>
    [(rY g i, (d : ℤ)), (fun j => -rY g i j, -(d : ℤ))]

private noncomputable def rowsPU (g : GameInput) (d : ℕ) (P U : Fin g.numTargets → Prop) :
    List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTargets).flatMap fun t =>
    [if P t then (fun j => -basis (jX t) j, -1) else (fun j => basis (jX t) j - basis jS j, 0),
     if U t then (basis (jX t), (d : ℤ) - 1)
       else (fun j => -basis (jX t) j - basis jS j, -(d : ℤ))]

private noncomputable def rowsE (g : GameInput) (d : ℕ)
    (E : Fin g.numTypes → Fin g.numTargets → Prop) :
    List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTypes).flatMap fun i =>
    (List.finRange g.numTargets).flatMap fun t =>
      if E i t then (List.finRange g.numTargets).map (rowE g d i t)
      else [(fun j => basis (jY i t) j - basis jS j, 0)]

private noncomputable def rowsDef (g : GameInput) (P U : Fin g.numTargets → Prop) :
    List ((Idx g → ℤ) × ℤ) :=
  (List.finRange g.numTargets).flatMap fun t =>
    (List.finRange g.numTargets).flatMap fun u =>
      if P t ∧ U u then [rowDef g t u] else []

private noncomputable def allRows (g : GameInput) (d : ℕ) (P U : Fin g.numTargets → Prop)
    (E : Fin g.numTypes → Fin g.numTargets → Prop) : List ((Idx g → ℤ) × ℤ) :=
  rowsS g d ++ rowsX g d ++ rowsY g d ++ rowsSumX g d ++ rowsSumY g d ++
    rowsPU g d P U ++ rowsE g d E ++ rowsDef g P U

/- Equivalence lemmas for each group of rows -/

private lemma rowE_iff (g : GameInput) (d : ℕ) (hd : 1 ≤ (d : ℚ))
    (i : Fin g.numTypes) (t u : Fin g.numTargets) (z : Idx g → ℚ) :
    let D := (d : ℚ)
    let s := z none / D
    let x t := z (some (.inl t)) / D
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    dotQ (rowE g d i t u).1 z ≤ ((rowE g d i t u).2 : ℚ) ↔ V i u - V i t ≤ s := by
  intro D s x V
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hDne : D ≠ 0 := hDpos.ne'
  set a_u := (g.attackerPayoff i u).1
  set b_u := (g.attackerPayoff i u).2
  set a_t := (g.attackerPayoff i t).1
  set b_t := (g.attackerPayoff i t).2
  set Q := a_u.den * b_u.den * a_t.den * b_t.den
  have hQpos : (0 : ℚ) < (Q : ℚ) := by
    have : 0 < Q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a_u.den_pos b_u.den_pos) a_t.den_pos) b_t.den_pos
    exact Nat.cast_pos.mpr this
  have h_au : a_u.den ∣ Q := ⟨b_u.den * a_t.den * b_t.den, by ring⟩
  have h_bu : b_u.den ∣ Q := ⟨a_u.den * a_t.den * b_t.den, by ring⟩
  have h_at : a_t.den ∣ Q := ⟨a_u.den * b_u.den * b_t.den, by ring⟩
  have h_bt : b_t.den ∣ Q := ⟨a_u.den * b_u.den * a_t.den, by ring⟩
  have hdot : dotQ (rowE g d i t u).1 z - ((rowE g d i t u).2 : ℚ) =
      ((Q : ℚ) * D) * (V i u - V i t - s) := by
    change dotQ (fun j => (mulClear Q b_u - mulClear Q a_u) * basis (jX u) j -
        (mulClear Q b_t - mulClear Q a_t) * basis (jX t) j - (Q : ℤ) * basis jS j) z -
        ((-(d : ℤ) * (mulClear Q a_u - mulClear Q a_t) : ℤ) : ℚ) = _
    rw [dotQ_sub, dotQ_sub, dotQ_smul, dotQ_smul, dotQ_smul, dotQ_basis, dotQ_basis, dotQ_basis]
    push_cast
    rw [mulClear_cast h_bu, mulClear_cast h_au, mulClear_cast h_bt, mulClear_cast h_at]
    have hzu : z (jX u) = D * x u := by simp [x, mul_div_cancel₀ _ hDne]
    have hzt : z (jX t) = D * x t := by simp [x, mul_div_cancel₀ _ hDne]
    have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
    rw [hzu, hzt, hzs]
    simp only [V, a_u, b_u, a_t, b_t, D]
    ring
  have hQD : 0 < (Q : ℚ) * D := mul_pos hQpos hDpos
  constructor
  · intro h
    have h1 : ((Q : ℚ) * D) * (V i u - V i t - s) ≤ 0 := by linarith
    have h2 : V i u - V i t - s ≤ 0 := by nlinarith
    linarith
  · intro h
    have h1 : ((Q : ℚ) * D) * (V i u - V i t - s) ≤ 0 := by nlinarith
    linarith

private lemma rowDef_iff (g : GameInput) (d : ℕ) (hd : 1 ≤ (d : ℚ))
    (t u : Fin g.numTargets) (z : Idx g → ℚ) :
    let D := (d : ℚ)
    let s := z none / D
    let y i t := z (some (.inr (i, t))) / D
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    dotQ (rowDef g t u).1 z ≤ ((rowDef g t u).2 : ℚ) ↔ G u - G t ≤ s := by
  intro D s y G
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hDne : D ≠ 0 := hDpos.ne'
  set Q_p := ∏ i : Fin g.numTypes, (g.prior i).den
  set du1 := (g.defenderPayoff u).1
  set du2 := (g.defenderPayoff u).2
  set dt1 := (g.defenderPayoff t).1
  set dt2 := (g.defenderPayoff t).2
  set Q_d := du1.den * du2.den * dt1.den * dt2.den
  set Q := Q_p * Q_d
  have hQp_pos : 0 < Q_p := Finset.prod_pos fun i _ => (g.prior i).den_pos
  have hQd_pos : 0 < Q_d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos du1.den_pos du2.den_pos) dt1.den_pos) dt2.den_pos
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hQp_pos hQd_pos)
  have h_du1 : du1.den ∣ Q_d := ⟨du2.den * dt1.den * dt2.den, by ring⟩
  have h_du2 : du2.den ∣ Q_d := ⟨du1.den * dt1.den * dt2.den, by ring⟩
  have h_dt1 : dt1.den ∣ Q_d := ⟨du1.den * du2.den * dt2.den, by ring⟩
  have h_dt2 : dt2.den ∣ Q_d := ⟨du1.den * du2.den * dt1.den, by ring⟩
  have h_p : ∀ i : Fin g.numTypes, (g.prior i).den ∣ Q_p :=
    fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hdot : dotQ (rowDef g t u).1 z = ((Q : ℚ) * D) * (G u - G t - s) := by
    change dotQ (fun j =>
      (∑ i : Fin g.numTypes,
        (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) * basis (jY i u) j) -
      (∑ i : Fin g.numTypes,
        (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) * basis (jY i t) j) -
      (Q : ℤ) * basis jS j) z = _
    rw [dotQ_sub, dotQ_sub, dotQ_sum, dotQ_sum, dotQ_smul, dotQ_basis]
    have hsumU :
        ∑ i : Fin g.numTypes,
          dotQ (fun j => (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) *
            basis (jY i u) j) z = ((Q : ℚ) * D) * G u := by
      have hterm : ∀ i : Fin g.numTypes,
          dotQ (fun j => (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) *
            basis (jY i u) j) z =
          ((Q : ℚ) * D) * ((g.prior i * y i u) * (du2 - du1)) := by
        intro i
        rw [dotQ_smul, dotQ_basis]
        push_cast
        rw [mulClear_cast (h_p i), mulClear_cast h_du2, mulClear_cast h_du1]
        have hzy : z (jY i u) = D * y i u := by simp [y, mul_div_cancel₀ _ hDne]
        rw [hzy]
        simp only [Q]
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hsumT :
        ∑ i : Fin g.numTypes,
          dotQ (fun j => (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) *
            basis (jY i t) j) z = ((Q : ℚ) * D) * G t := by
      have hterm : ∀ i : Fin g.numTypes,
          dotQ (fun j => (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) *
            basis (jY i t) j) z =
          ((Q : ℚ) * D) * ((g.prior i * y i t) * (dt2 - dt1)) := by
        intro i
        rw [dotQ_smul, dotQ_basis]
        push_cast
        rw [mulClear_cast (h_p i), mulClear_cast h_dt2, mulClear_cast h_dt1]
        have hzy : z (jY i t) = D * y i t := by simp [y, mul_div_cancel₀ _ hDne]
        rw [hzy]
        simp only [Q]
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
    rw [hsumU, hsumT, hzs]
    push_cast
    ring
  have hQD : 0 < (Q : ℚ) * D := mul_pos hQpos hDpos
  change dotQ (rowDef g t u).1 z ≤ ((0 : ℤ) : ℚ) ↔ G u - G t ≤ s
  rw [hdot, Int.cast_zero]
  constructor
  · intro h
    have h2 : G u - G t - s ≤ 0 := by nlinarith
    linarith
  · intro h
    nlinarith

private lemma allRows_iff (g : GameInput) (d : ℕ) (hd : 1 ≤ (d : ℚ))
    (P U : Fin g.numTargets → Prop) (E : Fin g.numTypes → Fin g.numTargets → Prop)
    (z : Idx g → ℚ) :
    (∀ row ∈ allRows g d P U E, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
    let D := (d : ℚ)
    let s := z none / D
    let x t := z (some (.inl t)) / D
    let y i t := z (some (.inr (i, t))) / D
    0 ≤ s ∧ s ≤ 1 ∧
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s)) ∧
    (∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s)) ∧
    ∀ t u, P t → U u → G u - G t ≤ s := by
  dsimp only
  set D := (d : ℚ)
  set s := z none / D
  set x : Fin g.numTargets → ℚ := fun t => z (some (.inl t)) / D
  set y : Fin g.numTypes → Fin g.numTargets → ℚ := fun i t => z (some (.inr (i, t))) / D
  set V : Fin g.numTypes → Fin g.numTargets → ℚ :=
    fun i t => (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
  set G : Fin g.numTargets → ℚ :=
    fun t => (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hDne : D ≠ 0 := hDpos.ne'
  have hS : (∀ row ∈ rowsS g d, dotQ row.1 z ≤ (row.2 : ℚ)) ↔ 0 ≤ s ∧ s ≤ 1 := by
    simp only [rowsS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      dotQ_neg, dotQ_basis, Int.cast_zero, Int.cast_natCast]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨div_nonneg (by linarith) hDpos.le, (div_le_one hDpos).mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hz0 : 0 ≤ z none := by
        have := (le_div_iff₀ hDpos).mp (by simpa [s] using h1)
        linarith
      have hz1 : z none ≤ D := (div_le_one hDpos).mp h2
      exact ⟨by linarith, hz1⟩
  have hX : (∀ row ∈ rowsX g d, dotQ row.1 z ≤ (row.2 : ℚ)) ↔ ∀ t, 0 ≤ x t ∧ x t ≤ 1 := by
    simp only [rowsX, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · intro h t
      have h1 : -z (jX t) ≤ 0 := by
        simpa [dotQ_neg, dotQ_basis] using h _ ⟨t, Or.inl rfl⟩
      have h2 : z (jX t) ≤ D := by
        simpa [dotQ_basis] using h _ ⟨t, Or.inr rfl⟩
      exact ⟨div_nonneg (by linarith) hDpos.le, (div_le_one hDpos).mpr h2⟩
    · rintro h row ⟨t, rfl | rfl⟩
      · simp only [dotQ_neg, dotQ_basis, Int.cast_zero]
        have hz0 : 0 ≤ z (jX t) := by
          have := (le_div_iff₀ hDpos).mp (by simpa [x] using (h t).1)
          linarith
        linarith
      · simp only [dotQ_basis, Int.cast_natCast]
        exact (div_le_one hDpos).mp (h t).2
  have hY : (∀ row ∈ rowsY g d, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1 := by
    simp only [rowsY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · intro h i t
      have h1 : -z (jY i t) ≤ 0 := by
        simpa [dotQ_neg, dotQ_basis] using h _ ⟨i, t, Or.inl rfl⟩
      have h2 : z (jY i t) ≤ D := by
        simpa [dotQ_basis] using h _ ⟨i, t, Or.inr rfl⟩
      exact ⟨div_nonneg (by linarith) hDpos.le, (div_le_one hDpos).mpr h2⟩
    · rintro h row ⟨i, t, rfl | rfl⟩
      · simp only [dotQ_neg, dotQ_basis, Int.cast_zero]
        have hz0 : 0 ≤ z (jY i t) := by
          have := (le_div_iff₀ hDpos).mp (by simpa [y] using (h i t).1)
          linarith
        linarith
      · simp only [dotQ_basis, Int.cast_natCast]
        exact (div_le_one hDpos).mp (h i t).2
  have hSumX : (∀ row ∈ rowsSumX g d, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      (∑ t, x t) = (g.1 : ℚ) := by
    have hdotX : dotQ (rX g) z = (∑ t, x t) * D := by
      unfold rX
      rw [dotQ_sum]
      simp_rw [dotQ_basis]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [x, div_mul_cancel₀ _ hDne]
    simp only [rowsSumX, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      dotQ_neg, hdotX]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      have heq : (∑ t, x t) * D = (g.1 : ℚ) * D := by linarith
      exact mul_right_cancel₀ hDne heq
    · intro h
      rw [h]
      exact ⟨by linarith, by linarith⟩
  have hSumY : (∀ row ∈ rowsSumY g d, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      ∀ i, (∑ t, y i t) = 1 := by
    have hdotY : ∀ i, dotQ (rY g i) z = (∑ t, y i t) * D := by
      intro i
      unfold rY
      rw [dotQ_sum]
      simp_rw [dotQ_basis]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [y, div_mul_cancel₀ _ hDne]
    simp only [rowsSumY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · intro h i
      have h1 : (∑ t, y i t) * D ≤ D := by
        simpa [hdotY i] using h _ ⟨i, Or.inl rfl⟩
      have h2 : -((∑ t, y i t) * D) ≤ -D := by
        simpa [dotQ_neg, hdotY i] using h _ ⟨i, Or.inr rfl⟩
      have heq : (∑ t, y i t) * D = 1 * D := by linarith
      exact mul_right_cancel₀ hDne heq
    · rintro h row ⟨i, rfl | rfl⟩
      · simp [hdotY i, h i, D]
      · simp [dotQ_neg, hdotY i, h i, D]
  have hPU : (∀ row ∈ rowsPU g d P U, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      ∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
        (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s) := by
    simp only [rowsPU, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    have hP_iff : ∀ t,
        let r : (Idx g → ℤ) × ℤ :=
          if P t then (fun j => -basis (jX t) j, -1)
          else (fun j => basis (jX t) j - basis jS j, 0)
        dotQ r.1 z ≤ (r.2 : ℚ) ↔
        (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) := by
      intro t
      dsimp only
      by_cases hp : P t
      · rw [if_pos hp]
        simp only [dotQ_neg, dotQ_basis, Int.cast_neg, Int.cast_one,
          hp, true_implies, not_true_eq_false, false_implies, and_true]
        have hzx : z (jX t) = D * x t := by simp [x, mul_div_cancel₀ _ hDne]
        rw [hzx]
        constructor
        · intro h
          rw [div_le_iff₀ hDpos]
          linarith
        · intro h
          have := (div_le_iff₀ hDpos).mp h
          linarith
      · rw [if_neg hp]
        simp only [dotQ_sub, dotQ_basis, Int.cast_zero,
          hp, false_implies, not_false_eq_true, true_implies, true_and]
        have hzx : z (jX t) = D * x t := by simp [x, mul_div_cancel₀ _ hDne]
        have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
        rw [hzx, hzs]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
    have hU_iff : ∀ t,
        let r : (Idx g → ℤ) × ℤ :=
          if U t then (basis (jX t), (d : ℤ) - 1)
          else (fun j => -basis (jX t) j - basis jS j, -(d : ℤ))
        dotQ r.1 z ≤ (r.2 : ℚ) ↔
        (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s) := by
      intro t
      dsimp only
      by_cases hu : U t
      · rw [if_pos hu]
        simp only [dotQ_basis, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          hu, true_implies, not_true_eq_false, false_implies, and_true]
        have hzx : z (jX t) = D * x t := by simp [x, mul_div_cancel₀ _ hDne]
        rw [hzx]
        constructor
        · intro h
          rw [div_le_iff₀ hDpos]
          linarith
        · intro h
          have := (div_le_iff₀ hDpos).mp h
          linarith
      · rw [if_neg hu]
        simp only [dotQ_sub, dotQ_neg, dotQ_basis, Int.cast_neg, Int.cast_natCast,
          hu, false_implies, not_false_eq_true, true_implies, true_and]
        have hzx : z (jX t) = D * x t := by simp [x, mul_div_cancel₀ _ hDne]
        have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
        rw [hzx, hzs]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
    constructor
    · intro h t
      have hp := (hP_iff t).mp (h _ ⟨t, Or.inl rfl⟩)
      have hu := (hU_iff t).mp (h _ ⟨t, Or.inr rfl⟩)
      exact ⟨hp.1, hp.2, hu.1, hu.2⟩
    · rintro h row ⟨t, rfl | rfl⟩
      · exact (hP_iff t).mpr ⟨(h t).1, (h t).2.1⟩
      · exact (hU_iff t).mpr ⟨(h t).2.2.1, (h t).2.2.2⟩
  have hE : (∀ row ∈ rowsE g d E, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      ∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s) := by
    simp only [rowsE, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h i t
      by_cases he : E i t
      · refine ⟨fun hne => absurd he hne, fun _ u => ?_⟩
        have hmem : rowE g d i t u ∈
            if E i t then (List.finRange g.numTargets).map (rowE g d i t)
            else [(fun j => basis (jY i t) j - basis jS j, 0)] := by
          rw [if_pos he]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        exact (rowE_iff g d hd i t u z).mp (h _ ⟨i, t, hmem⟩)
      · refine ⟨fun _ => ?_, fun he' => absurd he' he⟩
        have hmem : (fun j => basis (jY i t) j - basis jS j, (0 : ℤ)) ∈
            if E i t then (List.finRange g.numTargets).map (rowE g d i t)
            else [(fun j => basis (jY i t) j - basis jS j, 0)] := by
          rw [if_neg he]
          exact List.mem_cons_self ..
        have hle := h _ ⟨i, t, hmem⟩
        simp only [dotQ_sub, dotQ_basis, Int.cast_zero] at hle
        have hzy : z (jY i t) = D * y i t := by simp [y, mul_div_cancel₀ _ hDne]
        have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
        rw [hzy, hzs] at hle
        nlinarith
    · rintro h row ⟨i, t, hmem⟩
      by_cases he : E i t
      · rw [if_pos he] at hmem
        rcases List.mem_map.mp hmem with ⟨u, _, rfl⟩
        exact (rowE_iff g d hd i t u z).mpr ((h i t).2 he u)
      · rw [if_neg he] at hmem
        rcases List.mem_singleton.mp hmem with rfl
        simp only [dotQ_sub, dotQ_basis, Int.cast_zero]
        have hle := (h i t).1 he
        have hzy : z (jY i t) = D * y i t := by simp [y, mul_div_cancel₀ _ hDne]
        have hzs : z jS = D * s := by simp [s, mul_div_cancel₀ _ hDne]
        rw [hzy, hzs]
        nlinarith
  have hDef : (∀ row ∈ rowsDef g P U, dotQ row.1 z ≤ (row.2 : ℚ)) ↔
      ∀ t u, P t → U u → G u - G t ≤ s := by
    simp only [rowsDef, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h t u hpt huu
      have hmem : rowDef g t u ∈ if P t ∧ U u then [rowDef g t u] else [] := by
        rw [if_pos ⟨hpt, huu⟩]
        exact List.mem_singleton_self _
      exact (rowDef_iff g d hd t u z).mp (h _ ⟨t, u, hmem⟩)
    · rintro h row ⟨t, u, hmem⟩
      by_cases hpu : P t ∧ U u
      · rw [if_pos hpu] at hmem
        rcases List.mem_singleton.mp hmem with rfl
        exact (rowDef_iff g d hd t u z).mpr (h t u hpu.1 hpu.2)
      · rw [if_neg hpu] at hmem
        simp at hmem
  simp only [allRows, List.mem_append]
  constructor
  · intro h
    have h1 := hS.mp fun r hr => h r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr)))))))
    have h2 := hX.mp fun r hr => h r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr)))))))
    have h3 := hY.mp fun r hr => h r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))))
    have h4 := hSumX.mp fun r hr => h r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr)))))
    have h5 := hSumY.mp fun r hr => h r (Or.inl (Or.inl (Or.inl (Or.inr hr))))
    have h6 := hPU.mp fun r hr => h r (Or.inl (Or.inl (Or.inr hr)))
    have h7 := hE.mp fun r hr => h r (Or.inl (Or.inr hr))
    have h8 := hDef.mp fun r hr => h r (Or.inr hr)
    exact ⟨h1.1, h1.2, h4, h2, fun i => ⟨h5 i, fun t => (h3 i t).1⟩, h6, h7, h8⟩
  · rintro ⟨hs0, hs1, hsx, hx, hy, hpu, he, hdef⟩
    have hy1 : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1 := by
      intro i t
      refine ⟨(hy i).2 t, ?_⟩
      calc
        y i t ≤ ∑ u : Fin g.numTargets, y i u :=
          Finset.single_le_sum (fun u _ => (hy i).2 u) (Finset.mem_univ t)
        _ = 1 := (hy i).1
    intro r hr
    rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr
    · exact hS.mpr ⟨hs0, hs1⟩ r hr
    · exact hX.mpr hx r hr
    · exact hY.mpr hy1 r hr
    · exact hSumX.mpr hsx r hr
    · exact hSumY.mpr (fun i => (hy i).1) r hr
    · exact hPU.mpr hpu r hr
    · exact hE.mpr he r hr
    · exact hDef.mpr hdef r hr

/- Boundedness (no nonzero recessive direction) -/

private lemma allRows_bounded (g : GameInput) (d : ℕ)
    (P U : Fin g.numTargets → Prop) (E : Fin g.numTypes → Fin g.numTargets → Prop)
    (v : Idx g → ℚ) (hv : v ≠ 0) :
    ∃ row ∈ allRows g d P U E, 0 < dotQ row.1 v := by
  have hex : ∃ j : Idx g, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun j => Classical.byContradiction fun hne => h ⟨j, hne⟩)
  rcases hex with ⟨j, hj⟩
  have hmem_pair :
      (fun j' => -basis j j', (0 : ℤ)) ∈ allRows g d P U E ∧
      (basis j, (d : ℤ)) ∈ allRows g d P U E := by
    have hsub : ∀ r ∈ rowsS g d ++ rowsX g d ++ rowsY g d, r ∈ allRows g d P U E := by
      intro r hr
      simp only [allRows, List.mem_append] at hr ⊢
      tauto
    cases j with
    | none =>
      exact ⟨hsub _ (by simp [rowsS]), hsub _ (by simp [rowsS])⟩
    | some s =>
      cases s with
      | inl t =>
        have h1 : (fun j' => -basis (jX t) j', (0 : ℤ)) ∈ rowsX g d := by
          simp only [rowsX, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨t, Or.inl rfl⟩
        have h2 : (basis (jX t), (d : ℤ)) ∈ rowsX g d := by
          simp only [rowsX, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨t, Or.inr rfl⟩
        exact ⟨hsub _ (by simp [h1]), hsub _ (by simp [h2])⟩
      | inr p =>
        rcases p with ⟨i, t⟩
        have h1 : (fun j' => -basis (jY i t) j', (0 : ℤ)) ∈ rowsY g d := by
          simp only [rowsY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨i, t, Or.inl rfl⟩
        have h2 : (basis (jY i t), (d : ℤ)) ∈ rowsY g d := by
          simp only [rowsY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨i, t, Or.inr rfl⟩
        exact ⟨hsub _ (by simp [h1]), hsub _ (by simp [h2])⟩
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · refine ⟨_, hmem_pair.1, ?_⟩
    simp [dotQ_neg, dotQ_basis, hlt]
  · refine ⟨_, hmem_pair.2, ?_⟩
    simp [dotQ_basis, hgt]

/- Row count and entry magnitude bounds -/

private lemma allRows_length_le (g : GameInput) (d : ℕ)
    (P U : Fin g.numTargets → Prop) (E : Fin g.numTypes → Fin g.numTargets → Prop) :
    (allRows g d P U E).length ≤ ((BitstringEncoding.bitEncode g).length + 2) ^ 3 := by
  set L := (BitstringEncoding.bitEncode g).length
  have hT : g.numTargets ≤ L := numTargets_le_bitEncode g
  have hY : g.numTypes ≤ L := numTypes_le_bitEncode g
  have hS : (rowsS g d).length = 2 := rfl
  have hX : (rowsX g d).length ≤ g.numTargets * 2 := by
    refine (length_flatMap_le (List.finRange g.numTargets) _ 2 fun _ _ => by simp).trans ?_
    simp
  have hYlen : (rowsY g d).length ≤ g.numTypes * (g.numTargets * 2) := by
    refine (length_flatMap_le (List.finRange g.numTypes) _ (g.numTargets * 2) fun i _ => ?_).trans
      (by simp)
    refine (length_flatMap_le (List.finRange g.numTargets) _ 2 fun _ _ => by simp).trans ?_
    simp
  have hSumX : (rowsSumX g d).length = 2 := rfl
  have hSumY : (rowsSumY g d).length ≤ g.numTypes * 2 := by
    refine (length_flatMap_le (List.finRange g.numTypes) _ 2 fun _ _ => by simp).trans ?_
    simp
  have hPU : (rowsPU g d P U).length ≤ g.numTargets * 2 := by
    refine (length_flatMap_le (List.finRange g.numTargets) _ 2 fun _ _ => by simp).trans ?_
    simp
  have hE : (rowsE g d E).length ≤ g.numTypes * (g.numTargets * (g.numTargets + 1)) := by
    refine (length_flatMap_le (List.finRange g.numTypes) _
      (g.numTargets * (g.numTargets + 1)) fun i _ => ?_).trans (by simp)
    refine (length_flatMap_le (List.finRange g.numTargets) _ (g.numTargets + 1) fun t _ => ?_).trans
      (by simp)
    split_ifs <;> simp
  have hDef : (rowsDef g P U).length ≤ g.numTargets * g.numTargets := by
    refine (length_flatMap_le (List.finRange g.numTargets) _ g.numTargets fun t _ => ?_).trans
      (by simp)
    refine (length_flatMap_le (List.finRange g.numTargets) _ 1 fun u _ => ?_).trans (by simp)
    split_ifs <;> simp
  have hYT : g.numTypes * g.numTargets ≤ L * L := Nat.mul_le_mul hY hT
  have hTT : g.numTargets * g.numTargets ≤ L * L := Nat.mul_le_mul hT hT
  have hYTT : g.numTypes * (g.numTargets * (g.numTargets + 1)) ≤ L * (L * (L + 1)) :=
    Nat.mul_le_mul hY (Nat.mul_le_mul hT (Nat.add_le_add_right hT 1))
  have htot : (allRows g d P U E).length =
      (rowsS g d).length + (rowsX g d).length + (rowsY g d).length +
      (rowsSumX g d).length + (rowsSumY g d).length + (rowsPU g d P U).length +
      (rowsE g d E).length + (rowsDef g P U).length := by
    simp only [allRows, List.length_append]
  have hle : (allRows g d P U E).length ≤
      2 + g.numTargets * 2 + g.numTypes * (g.numTargets * 2) + 2 + g.numTypes * 2 +
      g.numTargets * 2 + g.numTypes * (g.numTargets * (g.numTargets + 1)) +
      g.numTargets * g.numTargets := by
    omega
  nlinarith

private lemma allRows_coeff_bound (g : GameInput) (hg : g.Valid) (d : ℕ)
    (P U : Fin g.numTargets → Prop) (E : Fin g.numTypes → Fin g.numTargets → Prop) :
    let B : ℕ := 2 ^ (2 * ((BitstringEncoding.bitEncode g).length + 2) ^ 2)
    ∀ row ∈ allRows g d P U E, ∀ j : Idx g, |row.1 j| ≤ (B : ℤ) := by
  intro B
  set L := (BitstringEncoding.bitEncode g).length
  have hT : g.numTargets ≤ L := numTargets_le_bitEncode g
  have hY : g.numTypes ≤ L := numTypes_le_bitEncode g
  have hB_ge_2 : (2 : ℤ) ≤ (B : ℤ) := by
    have : 2 ≤ B := by
      have h1 : 1 ≤ 2 * (L + 2) ^ 2 := by nlinarith
      exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) h1)
    exact_mod_cast this
  have hB_ge_1 : (1 : ℤ) ≤ (B : ℤ) := by linarith
  have hB_ge_T : (g.numTargets : ℤ) ≤ (B : ℤ) := by
    have h1 : g.numTargets ≤ 2 ^ L := hT.trans Nat.lt_two_pow_self.le
    have h2 : L ≤ 2 * (L + 2) ^ 2 := by nlinarith
    have h3 : g.numTargets ≤ B := h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
    exact_mod_cast h3
  have hrowE : ∀ i t u j, |(rowE g d i t u).1 j| ≤ (B : ℤ) := by
    intro i t u j
    set a_u := (g.attackerPayoff i u).1
    set b_u := (g.attackerPayoff i u).2
    set a_t := (g.attackerPayoff i t).1
    set b_t := (g.attackerPayoff i t).2
    set Q := a_u.den * b_u.den * a_t.den * b_t.den
    have hau := pair_rat_bounds_of_le (attackerPayoff_bitEncode_le g hg i u)
    have hat := pair_rat_bounds_of_le (attackerPayoff_bitEncode_le g hg i t)
    have hQ : Q ≤ 2 ^ (4 * L) := by
      calc
        Q = a_u.den * b_u.den * a_t.den * b_t.den := rfl
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ L * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hau.2.1 hau.2.2.2) hat.2.1) hat.2.2.2
        _ = 2 ^ (4 * L) := by ring
    have hcu : |mulClear Q b_u - mulClear Q a_u| ≤ (2 * 2 ^ (5 * L) : ℕ) := by
      have h1 : |mulClear Q b_u| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q b_u).trans ?_
        have : b_u.num.natAbs * Q ≤ 2 ^ (5 * L) := by
          calc
            b_u.num.natAbs * Q ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hau.2.2.1 hQ
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      have h2 : |mulClear Q a_u| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q a_u).trans ?_
        have : a_u.num.natAbs * Q ≤ 2 ^ (5 * L) := by
          calc
            a_u.num.natAbs * Q ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hau.1 hQ
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      calc
        |mulClear Q b_u - mulClear Q a_u|
            ≤ |mulClear Q b_u| + |mulClear Q a_u| := abs_sub _ _
        _ ≤ ((2 ^ (5 * L) : ℕ) : ℤ) + ((2 ^ (5 * L) : ℕ) : ℤ) := add_le_add h1 h2
        _ = ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by push_cast; ring
    have hct : |mulClear Q b_t - mulClear Q a_t| ≤ (2 * 2 ^ (5 * L) : ℕ) := by
      have h1 : |mulClear Q b_t| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q b_t).trans ?_
        have : b_t.num.natAbs * Q ≤ 2 ^ (5 * L) := by
          calc
            b_t.num.natAbs * Q ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hat.2.2.1 hQ
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      have h2 : |mulClear Q a_t| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q a_t).trans ?_
        have : a_t.num.natAbs * Q ≤ 2 ^ (5 * L) := by
          calc
            a_t.num.natAbs * Q ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hat.1 hQ
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      calc
        |mulClear Q b_t - mulClear Q a_t|
            ≤ |mulClear Q b_t| + |mulClear Q a_t| := abs_sub _ _
        _ ≤ ((2 ^ (5 * L) : ℕ) : ℤ) + ((2 ^ (5 * L) : ℕ) : ℤ) := add_le_add h1 h2
        _ = ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by push_cast; ring
    have hQle : (Q : ℤ) ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
      have : Q ≤ 2 ^ (5 * L) :=
        hQ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have h5 : ((5 * 2 ^ (5 * L) : ℕ) : ℤ) ≤ (B : ℤ) := by
      have hnat : 5 * 2 ^ (5 * L) ≤ B := by
        calc
          5 * 2 ^ (5 * L) ≤ 2 ^ 3 * 2 ^ (5 * L) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (5 * L + 3) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (2 * (L + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact_mod_cast hnat
    change |(mulClear Q b_u - mulClear Q a_u) * basis (jX u) j -
        (mulClear Q b_t - mulClear Q a_t) * basis (jX t) j - (Q : ℤ) * basis jS j| ≤ (B : ℤ)
    have htri1 := abs_sub ((mulClear Q b_u - mulClear Q a_u) * basis (jX u) j -
        (mulClear Q b_t - mulClear Q a_t) * basis (jX t) j) ((Q : ℤ) * basis jS j)
    have htri2 := abs_sub ((mulClear Q b_u - mulClear Q a_u) * basis (jX u) j)
        ((mulClear Q b_t - mulClear Q a_t) * basis (jX t) j)
    have hb1 := mul_basis_abs_le (mulClear Q b_u - mulClear Q a_u) (jX u) j
    have hb2 := mul_basis_abs_le (mulClear Q b_t - mulClear Q a_t) (jX t) j
    have hb3 : |(Q : ℤ) * basis jS j| ≤ (Q : ℤ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) Q)] using mul_basis_abs_le (Q : ℤ) jS j
    have hcomb : ((2 * 2 ^ (5 * L) : ℕ) : ℤ) + ((2 * 2 ^ (5 * L) : ℕ) : ℤ) +
        ((2 ^ (5 * L) : ℕ) : ℤ) = ((5 * 2 ^ (5 * L) : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hrowDef : ∀ t u j, |(rowDef g t u).1 j| ≤ (B : ℤ) := by
    intro t u j
    set Q_p := ∏ i : Fin g.numTypes, (g.prior i).den
    set du1 := (g.defenderPayoff u).1
    set du2 := (g.defenderPayoff u).2
    set dt1 := (g.defenderPayoff t).1
    set dt2 := (g.defenderPayoff t).2
    set Q_d := du1.den * du2.den * dt1.den * dt2.den
    set Q := Q_p * Q_d
    have hdu := pair_rat_bounds_of_le (defenderPayoff_bitEncode_le g u)
    have hdt := pair_rat_bounds_of_le (defenderPayoff_bitEncode_le g t)
    have hQp : Q_p ≤ 2 ^ (L * L) := by
      calc
        Q_p = ∏ i : Fin g.numTypes, (g.prior i).den := rfl
        _ ≤ ∏ _i : Fin g.numTypes, 2 ^ L :=
          Finset.prod_le_prod' fun i _ => (rat_bounds_of_le (prior_bitEncode_le g i)).2
        _ = (2 ^ L) ^ g.numTypes := by simp
        _ = 2 ^ (L * g.numTypes) := by rw [← pow_mul]
        _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left L hY)
    have hQd : Q_d ≤ 2 ^ (4 * L) := by
      calc
        Q_d = du1.den * du2.den * dt1.den * dt2.den := rfl
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ L * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdu.2.1 hdu.2.2.2) hdt.2.1) hdt.2.2.2
        _ = 2 ^ (4 * L) := by ring
    have hdu_int : |mulClear Q_d du2 - mulClear Q_d du1| ≤ ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by
      have h1 : |mulClear Q_d du2| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q_d du2).trans ?_
        have : du2.num.natAbs * Q_d ≤ 2 ^ (5 * L) := by
          calc
            du2.num.natAbs * Q_d ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hdu.2.2.1 hQd
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      have h2 : |mulClear Q_d du1| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q_d du1).trans ?_
        have : du1.num.natAbs * Q_d ≤ 2 ^ (5 * L) := by
          calc
            du1.num.natAbs * Q_d ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hdu.1 hQd
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      calc
        |mulClear Q_d du2 - mulClear Q_d du1|
            ≤ |mulClear Q_d du2| + |mulClear Q_d du1| := abs_sub _ _
        _ ≤ ((2 ^ (5 * L) : ℕ) : ℤ) + ((2 ^ (5 * L) : ℕ) : ℤ) := add_le_add h1 h2
        _ = ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by push_cast; ring
    have hdt_int : |mulClear Q_d dt2 - mulClear Q_d dt1| ≤ ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by
      have h1 : |mulClear Q_d dt2| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q_d dt2).trans ?_
        have : dt2.num.natAbs * Q_d ≤ 2 ^ (5 * L) := by
          calc
            dt2.num.natAbs * Q_d ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hdt.2.2.1 hQd
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      have h2 : |mulClear Q_d dt1| ≤ ((2 ^ (5 * L) : ℕ) : ℤ) := by
        refine (mulClear_abs_le Q_d dt1).trans ?_
        have : dt1.num.natAbs * Q_d ≤ 2 ^ (5 * L) := by
          calc
            dt1.num.natAbs * Q_d ≤ 2 ^ L * 2 ^ (4 * L) := Nat.mul_le_mul hdt.1 hQd
            _ = 2 ^ (5 * L) := by ring
        exact_mod_cast this
      calc
        |mulClear Q_d dt2 - mulClear Q_d dt1|
            ≤ |mulClear Q_d dt2| + |mulClear Q_d dt1| := abs_sub _ _
        _ ≤ ((2 ^ (5 * L) : ℕ) : ℤ) + ((2 ^ (5 * L) : ℕ) : ℤ) := add_le_add h1 h2
        _ = ((2 * 2 ^ (5 * L) : ℕ) : ℤ) := by push_cast; ring
    have hp_int : ∀ i : Fin g.numTypes,
        |mulClear Q_p (g.prior i)| ≤ ((2 ^ (L * L + L) : ℕ) : ℤ) := by
      intro i
      refine (mulClear_abs_le Q_p (g.prior i)).trans ?_
      have hi := (rat_bounds_of_le (prior_bitEncode_le g i)).1
      have : (g.prior i).num.natAbs * Q_p ≤ 2 ^ (L * L + L) := by
        calc
          (g.prior i).num.natAbs * Q_p ≤ 2 ^ L * 2 ^ (L * L) := Nat.mul_le_mul hi hQp
          _ = 2 ^ (L * L + L) := by rw [← pow_add, add_comm]
      exact_mod_cast this
    have hsum_bound : ∀ (c : ℤ) (v : Fin g.numTargets),
        |c| ≤ ((2 * 2 ^ (5 * L) : ℕ) : ℤ) →
        |∑ i : Fin g.numTypes, (mulClear Q_p (g.prior i) * c) * basis (jY i v) j| ≤
          ((2 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) := by
      intro c v hc
      calc
        |∑ i : Fin g.numTypes, (mulClear Q_p (g.prior i) * c) * basis (jY i v) j|
            ≤ ∑ i : Fin g.numTypes, |(mulClear Q_p (g.prior i) * c) * basis (jY i v) j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin g.numTypes, ((2 * 2 ^ (L * L + 6 * L) : ℕ) : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h3 : ((2 ^ (L * L + L) : ℕ) : ℤ) * ((2 * 2 ^ (5 * L) : ℕ) : ℤ) =
                  ((2 * 2 ^ (L * L + 6 * L) : ℕ) : ℤ) := by
                have : 2 ^ (L * L + L) * (2 * 2 ^ (5 * L)) = 2 * 2 ^ (L * L + 6 * L) := by
                  calc
                    2 ^ (L * L + L) * (2 * 2 ^ (5 * L))
                        = 2 * (2 ^ (L * L + L) * 2 ^ (5 * L)) := by ring
                    _ = 2 * 2 ^ (L * L + L + 5 * L) := by rw [← pow_add]
                    _ = 2 * 2 ^ (L * L + 6 * L) := by ring_nf
                exact_mod_cast this
              calc
                |(mulClear Q_p (g.prior i) * c) * basis (jY i v) j|
                    ≤ |mulClear Q_p (g.prior i) * c| :=
                      mul_basis_abs_le (mulClear Q_p (g.prior i) * c) (jY i v) j
                _ = |mulClear Q_p (g.prior i)| * |c| := abs_mul _ _
                _ ≤ ((2 ^ (L * L + L) : ℕ) : ℤ) * ((2 * 2 ^ (5 * L) : ℕ) : ℤ) :=
                      mul_le_mul (hp_int i) hc (abs_nonneg c) (Nat.cast_nonneg _)
                _ = ((2 * 2 ^ (L * L + 6 * L) : ℕ) : ℤ) := h3
        _ = (g.numTypes : ℤ) * ((2 * 2 ^ (L * L + 6 * L) : ℕ) : ℤ) := by simp
        _ ≤ ((2 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) := by
              have hnat : g.numTypes * (2 * 2 ^ (L * L + 6 * L)) ≤ 2 * 2 ^ (L * L + 7 * L) := by
                calc
                  g.numTypes * (2 * 2 ^ (L * L + 6 * L))
                      ≤ 2 ^ L * (2 * 2 ^ (L * L + 6 * L)) :=
                        Nat.mul_le_mul_right _ (hY.trans Nat.lt_two_pow_self.le)
                  _ = 2 * (2 ^ L * 2 ^ (L * L + 6 * L)) := by ring
                  _ = 2 * 2 ^ (L + (L * L + 6 * L)) := by rw [← pow_add]
                  _ = 2 * 2 ^ (L * L + 7 * L) := by ring_nf
              exact_mod_cast hnat
    have hQle : (Q : ℤ) ≤ ((2 ^ (L * L + 7 * L) : ℕ) : ℤ) := by
      have hnat : Q ≤ 2 ^ (L * L + 7 * L) := by
        calc
          Q = Q_p * Q_d := rfl
          _ ≤ 2 ^ (L * L) * 2 ^ (4 * L) := Nat.mul_le_mul hQp hQd
          _ = 2 ^ (L * L + 4 * L) := by rw [← pow_add]
          _ ≤ 2 ^ (L * L + 7 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have h5 : ((5 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) ≤ (B : ℤ) := by
      have hnat : 5 * 2 ^ (L * L + 7 * L) ≤ B := by
        calc
          5 * 2 ^ (L * L + 7 * L) ≤ 2 ^ 3 * 2 ^ (L * L + 7 * L) :=
            Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (L * L + 7 * L + 3) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (2 * (L + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact_mod_cast hnat
    change |(∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) * basis (jY i u) j) -
        (∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) * basis (jY i t) j) -
        (Q : ℤ) * basis jS j| ≤ (B : ℤ)
    have htri1 := abs_sub
        ((∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) * basis (jY i u) j) -
        (∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) * basis (jY i t) j))
        ((Q : ℤ) * basis jS j)
    have htri2 := abs_sub
        (∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d du2 - mulClear Q_d du1)) * basis (jY i u) j)
        (∑ i : Fin g.numTypes,
          (mulClear Q_p (g.prior i) * (mulClear Q_d dt2 - mulClear Q_d dt1)) * basis (jY i t) j)
    have hsu := hsum_bound _ u hdu_int
    have hst := hsum_bound _ t hdt_int
    have hbQ : |(Q : ℤ) * basis jS j| ≤ (Q : ℤ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) Q)] using mul_basis_abs_le (Q : ℤ) jS j
    have hcomb : ((2 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) + ((2 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) +
        ((2 ^ (L * L + 7 * L) : ℕ) : ℤ) = ((5 * 2 ^ (L * L + 7 * L) : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  intro row hrow j
  simp only [allRows, List.mem_append] at hrow
  rcases hrow with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr
  · simp only [rowsS, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simpa [abs_neg] using (basis_abs_le jS j).trans hB_ge_1
    · exact (basis_abs_le jS j).trans hB_ge_1
  · simp only [rowsX, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨t, rfl | rfl⟩
    · simpa [abs_neg] using (basis_abs_le (jX t) j).trans hB_ge_1
    · exact (basis_abs_le (jX t) j).trans hB_ge_1
  · simp only [rowsY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨i, t, rfl | rfl⟩
    · simpa [abs_neg] using (basis_abs_le (jY i t) j).trans hB_ge_1
    · exact (basis_abs_le (jY i t) j).trans hB_ge_1
  · simp only [rowsSumX, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hrX : |rX g j| ≤ (g.numTargets : ℤ) := by
      unfold rX
      calc
        |∑ t : Fin g.numTargets, basis (jX t) j|
            ≤ ∑ t : Fin g.numTargets, |basis (jX t) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin g.numTargets, (1 : ℤ) := Finset.sum_le_sum fun t _ => basis_abs_le _ _
        _ = (g.numTargets : ℤ) := by simp
    rcases hr with rfl | rfl
    · exact hrX.trans hB_ge_T
    · simpa [abs_neg] using hrX.trans hB_ge_T
  · simp only [rowsSumY, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨i, rfl | rfl⟩
    · have hrY : |rY g i j| ≤ (g.numTargets : ℤ) := by
        unfold rY
        calc
          |∑ t : Fin g.numTargets, basis (jY i t) j|
              ≤ ∑ t : Fin g.numTargets, |basis (jY i t) j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin g.numTargets, (1 : ℤ) := Finset.sum_le_sum fun t _ => basis_abs_le _ _
          _ = (g.numTargets : ℤ) := by simp
      exact hrY.trans hB_ge_T
    · have hrY : |rY g i j| ≤ (g.numTargets : ℤ) := by
        unfold rY
        calc
          |∑ t : Fin g.numTargets, basis (jY i t) j|
              ≤ ∑ t : Fin g.numTargets, |basis (jY i t) j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin g.numTargets, (1 : ℤ) := Finset.sum_le_sum fun t _ => basis_abs_le _ _
          _ = (g.numTargets : ℤ) := by simp
      simpa [abs_neg] using hrY.trans hB_ge_T
  · simp only [rowsPU, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨t, rfl | rfl⟩
    · by_cases hp : P t
      · simp only [if_pos hp, abs_neg]
        exact (basis_abs_le (jX t) j).trans hB_ge_1
      · simp only [if_neg hp]
        have := (abs_sub (basis (jX t) j) (basis jS j)).trans
          (add_le_add (basis_abs_le (jX t) j) (basis_abs_le jS j))
        linarith
    · by_cases hu : U t
      · simp only [if_pos hu]
        exact (basis_abs_le (jX t) j).trans hB_ge_1
      · simp only [if_neg hu]
        have := (abs_sub (-basis (jX t) j) (basis jS j)).trans
          (add_le_add (by simpa [abs_neg] using basis_abs_le (jX t) j) (basis_abs_le jS j))
        linarith
  · simp only [rowsE, List.mem_flatMap, List.mem_finRange, true_and] at hr
    rcases hr with ⟨i, t, hmem⟩
    by_cases he : E i t
    · rw [if_pos he] at hmem
      rcases List.mem_map.mp hmem with ⟨u, _, rfl⟩
      exact hrowE i t u j
    · rw [if_neg he] at hmem
      rcases List.mem_singleton.mp hmem with rfl
      have := (abs_sub (basis (jY i t) j) (basis jS j)).trans
        (add_le_add (basis_abs_le (jY i t) j) (basis_abs_le jS j))
      linarith
  · simp only [rowsDef, List.mem_flatMap, List.mem_finRange, true_and] at hr
    rcases hr with ⟨t, u, hmem⟩
    by_cases hpu : P t ∧ U u
    · rw [if_pos hpu] at hmem
      rcases List.mem_singleton.mp hmem with rfl
      exact hrowDef t u j
    · rw [if_neg hpu] at hmem
      simp at hmem

/- Overall Gram determinant size bound -/

private lemma gram_size_nat (M c n : ℕ) (hM : 2 ≤ M) (hc : c ≤ M ^ 2) (hn : n ≤ M ^ 3) :
    c.factorial * (n * (2 ^ (2 * M ^ 2)) ^ 2) ^ c < 2 ^ (M ^ 8) := by
  have hfac : c.factorial ≤ 2 ^ (M ^ 4) := by
    refine (factorial_le_two_pow_sq c).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      c * c ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul hc hc
      _ = M ^ 4 := by ring
  have hn2 : n ≤ 2 ^ (M ^ 3) := hn.trans Nat.lt_two_pow_self.le
  have hB2 : (2 ^ (2 * M ^ 2)) ^ 2 = 2 ^ (4 * M ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hbase : n * (2 ^ (2 * M ^ 2)) ^ 2 ≤ 2 ^ (M ^ 3 + 4 * M ^ 2) := by
    rw [hB2, pow_add]
    exact Nat.mul_le_mul_right _ hn2
  have hpow : (n * (2 ^ (2 * M ^ 2)) ^ 2) ^ c ≤ 2 ^ (M ^ 5 + 4 * M ^ 4) := by
    calc
      (n * (2 ^ (2 * M ^ 2)) ^ 2) ^ c ≤ (2 ^ (M ^ 3 + 4 * M ^ 2)) ^ c :=
        Nat.pow_le_pow_left hbase c
      _ = 2 ^ ((M ^ 3 + 4 * M ^ 2) * c) := by rw [← pow_mul]
      _ ≤ 2 ^ ((M ^ 3 + 4 * M ^ 2) * M ^ 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
      _ = 2 ^ (M ^ 5 + 4 * M ^ 4) := by congr 1; ring
  have hprod : c.factorial * (n * (2 ^ (2 * M ^ 2)) ^ 2) ^ c ≤ 2 ^ (M ^ 5 + 5 * M ^ 4) := by
    calc
      c.factorial * (n * (2 ^ (2 * M ^ 2)) ^ 2) ^ c
          ≤ 2 ^ (M ^ 4) * 2 ^ (M ^ 5 + 4 * M ^ 4) := Nat.mul_le_mul hfac hpow
      _ = 2 ^ (M ^ 5 + 5 * M ^ 4) := by rw [← pow_add]; congr 1; ring
  have hexp : M ^ 5 + 5 * M ^ 4 < M ^ 8 := by
    have hM2 : 4 ≤ M ^ 2 := by nlinarith
    have hM4_pos : 0 < M ^ 4 := by positivity
    have hlt : M + 5 < M ^ 4 := by nlinarith
    calc
      M ^ 5 + 5 * M ^ 4 = M ^ 4 * (M + 5) := by ring
      _ < M ^ 4 * M ^ 4 := Nat.mul_lt_mul_of_pos_left hlt hM4_pos
      _ = M ^ 8 := by ring
  exact hprod.trans_lt (Nat.pow_lt_pow_right (by decide) hexp)

private lemma gram_size_bound (g : GameInput) (n : ℕ)
    (hn : n ≤ ((BitstringEncoding.bitEncode g).length + 2) ^ 3) :
    let M : ℕ := (BitstringEncoding.bitEncode g).length + 2
    let B : ℕ := 2 ^ (2 * M ^ 2)
    ((Fintype.card (Idx g)).factorial : ℚ) * ((n : ℚ) * (B : ℚ) ^ 2) ^ Fintype.card (Idx g) <
      (2 : ℚ) ^ (M ^ 8) := by
  intro M B
  have hM : 2 ≤ M := by simp [M]
  have hc : Fintype.card (Idx g) ≤ M ^ 2 := by
    have hcard : Fintype.card (Idx g) = g.numTargets + g.numTypes * g.numTargets + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    have hT : g.numTargets ≤ (BitstringEncoding.bitEncode g).length := numTargets_le_bitEncode g
    have hY : g.numTypes ≤ (BitstringEncoding.bitEncode g).length := numTypes_le_bitEncode g
    have hYT : g.numTypes * g.numTargets ≤
        (BitstringEncoding.bitEncode g).length * (BitstringEncoding.bitEncode g).length :=
      Nat.mul_le_mul hY hT
    rw [hcard]
    dsimp only [M]
    nlinarith
  have hnat := gram_size_nat M (Fintype.card (Idx g)) n hM hc hn
  have hq : (((Fintype.card (Idx g)).factorial * (n * B ^ 2) ^ Fintype.card (Idx g) : ℕ) : ℚ) <
      ((2 ^ (M ^ 8) : ℕ) : ℚ) := Nat.cast_lt.mpr hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq

end Arxiv261008796H3Proof

theorem OMA.solution :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H1_R1.H3 := by
  refine ⟨8, ?_⟩
  intro g hg d hd P U E
  let rows := Arxiv261008796H3Proof.allRows g d P U E
  let B : ℕ := 2 ^ (2 * ((BitstringEncoding.bitEncode g).length + 2) ^ 2)
  let A : Matrix (Fin rows.length) (Arxiv261008796H3Proof.Idx g) ℤ :=
    fun i j => (rows.get i).1 j
  let b : Fin rows.length → ℤ := fun i => (rows.get i).2
  have hmulVec : ∀ (v : Arxiv261008796H3Proof.Idx g → ℚ) (i : Fin rows.length),
      (A.map (Int.castRingHom ℚ)).mulVec v i = Arxiv261008796H3Proof.dotQ (rows.get i).1 v := by
    intro v i
    rfl
  refine ⟨rows.length, B, A, b, ?_, ?_, ?_, ?_⟩
  · exact Arxiv261008796H3Proof.gram_size_bound g rows.length
      (Arxiv261008796H3Proof.allRows_length_le g d P U E)
  · intro i j
    exact Arxiv261008796H3Proof.allRows_coeff_bound g hg d P U E
      (rows.get i) (List.get_mem rows i) j
  · intro v hv
    obtain ⟨row, hmem, hpos⟩ := Arxiv261008796H3Proof.allRows_bounded g d P U E v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    refine ⟨i, ?_⟩
    rw [hmulVec]
    exact hpos
  · intro z
    have hmul : (∀ i : Fin rows.length,
        (A.map (Int.castRingHom ℚ)).mulVec z i ≤ (b i : ℚ)) ↔
        (∀ row ∈ rows, Arxiv261008796H3Proof.dotQ row.1 z ≤ (row.2 : ℚ)) := by
      constructor
      · intro h row hmem
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
        have hi := h i
        rw [hmulVec] at hi
        exact hi
      · intro h i
        rw [hmulVec]
        exact h (rows.get i) (List.get_mem rows i)
    rw [hmul]
    exact Arxiv261008796H3Proof.allRows_iff g d hd P U E z
