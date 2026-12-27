import OMAReductions.R_oeis_a198245_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a198245_R1_H1_R1.H1`: among odd `n` with `45 < n ≤ 345`,
a kernel-verified modular sum check shows that only `n = 149` and `n = 241` can satisfy
`∑ j ∈ (Icc 1 (n / 4)).filter (Coprime n), ((j : ZMod n)⁻¹) ^ 2 = 0`.
For `p ∈ {149, 241}`, a kernel-verified modular recurrence for `eulerTable` proves
`(p : ℤ) ∣ eulerE ((p - 3) / 2)`.
-/

namespace OMA.Proof_oeis_a198245_R1_H1_R1_H1

open OMA.S_oeis_a198245
open scoped BigOperators

/-! ### Part 1: Fast modular computation of `eulerE k mod p` -/

private theorem getD_append_singleton {α : Type*} (l : List α) (x d : α) (j : ℕ) :
    (l ++ [x]).getD j d =
      if j < l.length then l.getD j d else if j = l.length then x else d := by
  induction l generalizing j with
  | nil => cases j <;> simp
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ j' => simpa [Nat.succ_lt_succ_iff] using ih j'

private def nextRowAux (p prev : ℕ) : List ℕ → List ℕ
  | [] => [prev % p]
  | a :: rest => (prev + a) % p :: nextRowAux p a rest

private def nextRow (p : ℕ) (r : List ℕ) : List ℕ := nextRowAux p 0 r

private theorem nextRowAux_getD_zero (p prev : ℕ) (r : List ℕ) :
    (nextRowAux p prev r).getD 0 0 = (prev + r.getD 0 0) % p := by
  cases r with
  | nil => simp [nextRowAux]
  | cons a rest => simp [nextRowAux]

private theorem nextRowAux_getD_succ (p prev : ℕ) (r : List ℕ) (i : ℕ) :
    (nextRowAux p prev r).getD (i + 1) 0 = (r.getD i 0 + r.getD (i + 1) 0) % p := by
  induction r generalizing prev i with
  | nil => simp [nextRowAux]
  | cons a rest ih =>
    cases i with
    | zero => simpa [nextRowAux] using nextRowAux_getD_zero p a rest
    | succ j => simpa [nextRowAux] using ih a j

private theorem nextRow_choose (p m : ℕ) (r : List ℕ)
    (hr : ∀ i, r.getD i 0 = Nat.choose m i % p) :
    ∀ i, (nextRow p r).getD i 0 = Nat.choose (m + 1) i % p := by
  intro i
  cases i with
  | zero =>
    rw [nextRow, nextRowAux_getD_zero, hr 0]
    simp
  | succ j =>
    rw [nextRow, nextRowAux_getD_succ, hr j, hr (j + 1)]
    simp [Nat.choose_succ_succ, Nat.add_mod]

private def dotEven (p : ℕ) : List ℕ → List ℕ → ℕ
  | a :: _ :: rs, b :: ts => (a * b + dotEven p rs ts) % p
  | a :: [], b :: _ => (a * b) % p
  | _, _ => 0

private theorem dotEven_cast (p : ℕ) (r t : List ℕ) :
    ((dotEven p r t : ℕ) : ZMod p) =
      ∑ j ∈ Finset.range t.length,
        ((r.getD (2 * j) 0 : ℕ) : ZMod p) * ((t.getD j 0 : ℕ) : ZMod p) := by
  induction t generalizing r with
  | nil =>
    cases r <;> simp [dotEven]
  | cons b ts ih =>
    cases r with
    | nil =>
      simp [dotEven]
    | cons a rs =>
      cases rs with
      | nil =>
        rw [List.length_cons, Finset.sum_range_succ']
        simp [dotEven, ZMod.natCast_mod]
      | cons c rs' =>
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [dotEven, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
          List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero]
        have hstep :
            ∑ j ∈ Finset.range ts.length,
              (((a :: c :: rs').getD (2 * (j + 1)) 0 : ℕ) : ZMod p) *
                ((ts.getD j 0 : ℕ) : ZMod p) =
            ∑ j ∈ Finset.range ts.length,
              ((rs'.getD (2 * j) 0 : ℕ) : ZMod p) * ((ts.getD j 0 : ℕ) : ZMod p) := by
          apply Finset.sum_congr rfl
          intro j _
          have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [hidx, List.getD_cons_succ, List.getD_cons_succ]
        rw [hstep, ← ih rs', add_comm]

private def eulerStateMod (p : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([1 % p], [1 % p])
  | k + 1 =>
    let (row, tbl) := eulerStateMod p k
    let row2 := nextRow p (nextRow p row)
    let s := dotEven p row2 tbl % p
    (row2, tbl ++ [(p - s) % p])

private theorem eulerStateMod_spec (p : ℕ) (hp : 0 < p) :
    ∀ k, (∀ i, (eulerStateMod p k).1.getD i 0 = Nat.choose (2 * k) i % p) ∧
      (eulerStateMod p k).2.length = k + 1 ∧
      ∀ j, (((eulerStateMod p k).2.getD j 0 : ℕ) : ZMod p) =
        (((eulerTable k).getD j 0 : ℤ) : ZMod p)
  | 0 => by
    refine ⟨?_, rfl, ?_⟩
    · intro i
      cases i with
      | zero => simp [eulerStateMod]
      | succ j => simp [eulerStateMod]
    · intro j
      cases j with
      | zero => simp [eulerStateMod, eulerTable, ZMod.natCast_mod]
      | succ j' => simp [eulerStateMod, eulerTable]
  | k + 1 => by
    obtain ⟨hrow, hlen, htbl⟩ := eulerStateMod_spec p hp k
    set row := (eulerStateMod p k).1
    set tbl := (eulerStateMod p k).2
    set row2 := nextRow p (nextRow p row)
    have hrow2 : ∀ i, row2.getD i 0 = Nat.choose (2 * (k + 1)) i % p := by
      have h1 := nextRow_choose p (2 * k) row hrow
      have h2 := nextRow_choose p (2 * k + 1) (nextRow p row) h1
      simpa [row2, show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using h2
    have hlenE : (eulerTable k).length = k + 1 := by
      clear hrow hlen htbl row tbl row2 hrow2
      induction k with
      | zero => rfl
      | succ n ih => simp [eulerTable, ih]
    refine ⟨hrow2, by simp [eulerStateMod, tbl, hlen], ?_⟩
    intro j
    simp only [eulerStateMod, eulerTable]
    rw [getD_append_singleton, getD_append_singleton, hlen, hlenE]
    by_cases hj : j < k + 1
    · simp only [hj, ↓reduceIte]
      exact htbl j
    · by_cases hjEq : j = k + 1
      · subst hjEq
        simp only [lt_irrefl, ↓reduceIte]
        have hsle : dotEven p row2 tbl % p ≤ p := le_of_lt (Nat.mod_lt _ hp)
        rw [ZMod.natCast_mod, Nat.cast_sub hsle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
        rw [dotEven_cast, hlen, Int.cast_neg, Int.cast_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hrow2 (2 * i), ZMod.natCast_mod, htbl i, Int.cast_mul, Int.cast_natCast]
      · simp [hj, hjEq]

private theorem dvd_eulerE_of_mod_zero (p k : ℕ) (hp : 0 < p)
    (h : (eulerStateMod p k).2.getD k 0 = 0) :
    (p : ℤ) ∣ eulerE k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hspec := (eulerStateMod_spec p hp k).2.2 k
  unfold eulerE
  rw [← hspec, h, Nat.cast_zero]

private theorem euler_149 : (eulerStateMod 149 73).2.getD 73 0 = 0 := by
  decide +kernel

private theorem euler_241 : (eulerStateMod 241 119).2.getD 119 0 = 0 := by
  decide +kernel

/-! ### Part 2: Fast kernel check of the inverse-square sum for odd `47 ≤ n ≤ 345` -/

private def xgcdFuel : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, old_s, _ => old_s
  | _ + 1, _, 0, old_s, _ => old_s
  | fuel + 1, a, b, old_s, s =>
    xgcdFuel fuel b (a % b) s (old_s - ((a / b : ℕ) : ℤ) * s)

private def invMod (j n : ℕ) : ℕ :=
  let s := xgcdFuel 20 j n 1 0
  ((s % (n : ℤ) + (n : ℤ)) % (n : ℤ)).toNat

private def sumInvSqLoop (n : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, 0)
  | j + 1 =>
    let (ok, acc) := sumInvSqLoop n j
    if Nat.gcd (j + 1) n == 1 then
      let u := invMod (j + 1) n
      (ok && (((j + 1) * u) % n == 1), (acc + u * u) % n)
    else
      (ok, acc)

private theorem zmod_inv_of_mul_mod_eq_one {n a u : ℕ} (h : (a * u) % n = 1) :
    ((a : ZMod n)⁻¹) = (u : ZMod n) := by
  have hmul : (a : ZMod n) * (u : ZMod n) = 1 := by
    have hcast : (((a * u) % n : ℕ) : ZMod n) = (1 : ZMod n) := by rw [h]; simp
    simpa [ZMod.natCast_mod, Nat.cast_mul] using hcast
  have hunit : IsUnit (a : ZMod n) := isUnit_iff_exists_inv.mpr ⟨(u : ZMod n), hmul⟩
  have hinv : (a : ZMod n) * (a : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit (a : ZMod n) hunit
  calc
    (a : ZMod n)⁻¹ = 1 * (a : ZMod n)⁻¹ := (one_mul _).symm
    _ = ((u : ZMod n) * (a : ZMod n)) * (a : ZMod n)⁻¹ := by rw [mul_comm (u : ZMod n), hmul]
    _ = (u : ZMod n) * ((a : ZMod n) * (a : ZMod n)⁻¹) := mul_assoc _ _ _
    _ = (u : ZMod n) := by rw [hinv, mul_one]

private theorem sumInvSqLoop_sound (n : ℕ) :
    ∀ m, (sumInvSqLoop n m).1 = true →
      (((sumInvSqLoop n m).2 : ℕ) : ZMod n) =
        ∑ j ∈ (Finset.Icc 1 m).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹) ^ 2
  | 0, _ => by simp [sumInvSqLoop]
  | m + 1, hok => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ (Finset.Icc 1 m).filter (fun j => j.Coprime n) := by
      simp
    simp only [sumInvSqLoop] at hok ⊢
    split at hok
    · rename_i hgcd
      simp only [hgcd, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨hok', hmul⟩
      have hcop : (m + 1).Coprime n := by simpa [Nat.Coprime] using hgcd
      rw [hIcc, Finset.filter_insert, if_pos hcop, Finset.sum_insert hnotmem]
      rw [← sumInvSqLoop_sound n m hok']
      have hinv := zmod_inv_of_mul_mod_eq_one hmul
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hinv, sq, add_comm]
    · rename_i hgcd
      simp only [hgcd]
      have hncop : ¬ (m + 1).Coprime n := by
        intro hc
        exact hgcd (by simpa [Nat.Coprime] using hc)
      rw [hIcc, Finset.filter_insert, if_neg hncop]
      exact sumInvSqLoop_sound n m hok

private def checkOdd (n : ℕ) : Bool :=
  if n == 149 || n == 241 then true
  else
    let (ok, acc) := sumInvSqLoop n (n / 4)
    ok && (acc % n != 0)

private def checkOddRange : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, n => checkOdd n && checkOddRange steps (n + 2)

private theorem checkOddRange_sound :
    ∀ steps start, checkOddRange steps start = true →
      ∀ n, start ≤ n → n < start + 2 * steps → (n - start) % 2 = 0 → checkOdd n = true
  | 0, start, _, n, hlo, hhi, _ => by omega
  | steps + 1, start, hchk, n, hlo, hhi, hpar => by
    simp only [checkOddRange, Bool.and_eq_true] at hchk
    by_cases heq : n = start
    · subst heq; exact hchk.1
    · exact checkOddRange_sound steps (start + 2) hchk.2 n (by omega) (by omega) (by omega)

private theorem check_chunk1 : checkOddRange 50 47 = true := by decide +kernel
private theorem check_chunk2 : checkOddRange 50 147 = true := by decide +kernel
private theorem check_chunk3 : checkOddRange 50 247 = true := by decide +kernel

private theorem checkOdd_all (n : ℕ) (hlo : 45 < n) (hhi : n ≤ 345) (hodd : Odd n) :
    checkOdd n = true := by
  obtain ⟨k, rfl⟩ := hodd
  by_cases h1 : 2 * k + 1 < 147
  · exact checkOddRange_sound 50 47 check_chunk1 (2 * k + 1) (by omega) (by omega) (by omega)
  · by_cases h2 : 2 * k + 1 < 247
    · exact checkOddRange_sound 50 147 check_chunk2 (2 * k + 1) (by omega) (by omega) (by omega)
    · exact checkOddRange_sound 50 247 check_chunk3 (2 * k + 1) (by omega) (by omega) (by omega)

end OMA.Proof_oeis_a198245_R1_H1_R1_H1

open OMA.S_oeis_a198245 OMA.Proof_oeis_a198245_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1.H1 := by
  intro n hlo hhi hodd hsum
  by_cases h149 : n = 149
  · subst h149
    exact ⟨149, by norm_num, by omega, dvd_refl 149,
      dvd_eulerE_of_mod_zero 149 73 (by omega) euler_149⟩
  · by_cases h241 : n = 241
    · subst h241
      exact ⟨241, by norm_num, by omega, dvd_refl 241,
        dvd_eulerE_of_mod_zero 241 119 (by omega) euler_241⟩
    · exfalso
      have hchk := checkOdd_all n hlo hhi hodd
      unfold checkOdd at hchk
      have hne : (n == 149 || n == 241) = false := by
        simp [h149, h241]
      rw [hne] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      rcases hchk with ⟨hok, hnz⟩
      have heq := sumInvSqLoop_sound n (n / 4) hok
      rw [hsum] at heq
      rw [ZMod.natCast_eq_zero_iff] at heq
      exact hnz (Nat.mod_eq_zero_of_dvd heq)
