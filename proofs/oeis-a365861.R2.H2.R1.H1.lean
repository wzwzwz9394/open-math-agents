import OMAReductions.R_oeis_a365861_R2_H2_R1

open OMA.S_oeis_a365861

private def bits : ℕ := 0x8a440c0848acc8a40242a0a42a6ea0428c80284006a2080a80ce20080408c84a22486022c8a088604e26022ca240c0a6400a0e488006a08c86a22c08c84a2602480a620c8ec2a284a84082000e24c0480020a4a820648682c6a2c0ac8262222642a40468e0200842a8884e84620826480428c2ca8422ec8a80440a48628028042ee26e040a860242c806e0620ec88400e8e42422468a40ce0660c650
private def revBits : ℕ := 0x5318330398128b12212138b801089b82303b009a12030a8103b23ba100a00a309281100a89ba210a9a18a100932082310b9088aa10802038b1012a1322223209a81a2b1a0b093020a92820009019
private def semi (k : ℕ) : Bool := bits.testBit k

private theorem semi_spec (k : ℕ) (hk : k < 1253) : semi k = true ↔ IsSemi k :=
  (by decide +kernel : ∀ i : Fin 1253, semi i.val = true ↔ i.val.primeFactorsList.length = 2) ⟨k,hk⟩

private def good (l : List ℕ) (k : ℕ) : Prop :=
  IsSemi k ∧ k ∉ l ∧ IsSemi (Nat.dist k (l.getLastD 0)) ∧ IsSemi (k + l.getLastD 0)


private def eligible (t : ℕ) : ℕ :=
  bits &&& (bits >>> t) &&& ((bits <<< t) ||| (revBits >>> (626-t)))

private theorem dist_bit (t k : ℕ) (ht : t < 627) (_hk : k < 627) :
    ((bits <<< t) ||| (revBits >>> (626-t))).testBit k = semi (Nat.dist k t) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hr := (by decide +kernel : ∀ i : Fin 627, revBits.testBit i.val = semi (626-i.val))
  by_cases h : k < t
  · rw [hr ⟨626-t+k, by omega⟩]
    simp [Nat.dist, show 626-(626-t+k) = t-k by omega, show k-t=0 by omega, show ¬k ≥ t by omega]
  · have z : revBits.testBit (626-t+k) = false := by
      by_cases he : k = t
      · rw [show 626-t+k = 626 by omega]; decide
      · apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by decide +kernel : revBits < (2:ℕ)^627) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [z]
    simp [semi, Nat.dist, show t-k=0 by omega, show k ≥ t by omega]

private def used : List ℕ → ℕ
  | [] => 0
  | k :: l => (2^k) ||| used l

private theorem used_spec (l : List ℕ) (k : ℕ) : (used l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [used]
  | cons x l ih =>
    simp only [used, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def available (l : List ℕ) : ℕ :=
  let a := eligible (l.getLastD 0)
  a ^^^ (a &&& used l)

private theorem available_spec (l : List ℕ) (ht : l.getLastD 0 < 627) (k : ℕ) (hk : k < 627) :
    (available l).testBit k = true ↔ good l k := by
  have hd : Nat.dist k (l.getLastD 0) < 1253 := by unfold Nat.dist; omega
  have h : (eligible (l.getLastD 0)).testBit k = true ↔
      IsSemi k ∧ IsSemi (k + l.getLastD 0) ∧ IsSemi (Nat.dist k (l.getLastD 0)) := by
    rw [eligible, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, dist_bit _ _ ht hk, Nat.add_comm]
    change (semi k && semi (k + l.getLastD 0) && semi (Nat.dist k (l.getLastD 0))) = true ↔ _
    simp only [Bool.and_eq_true, semi_spec _ (by omega : k < 1253),
      semi_spec _ hd, semi_spec (k+l.getLastD 0) (by omega), and_assoc]
  rw [available, Nat.testBit_xor, Nat.testBit_and]
  have hh : good l k ↔ (eligible (l.getLastD 0)).testBit k = true ∧ ¬(used l).testBit k = true := by
    rw [h, used_spec]
    unfold good
    tauto
  rw [hh]
  generalize (eligible (l.getLastD 0)).testBit k = a
  generalize (used l).testBit k = b
  cases a <;> cases b <;> decide

private theorem correct (l : List ℕ) (ht : l.getLastD 0 < 627) (k : ℕ) (hk : k < 627)
    (hp : (available l).testBit k = true) (hz : available l % 2^k = 0) :
    sInf {j | good l j} = k := by
  have e : k ∈ {v | good l v} := (available_spec l ht k hk).mp hp
  have le := Nat.sInf_le e
  refine le_antisymm le (Nat.le_of_not_gt fun lt => ?_)
  let j := sInf {v | good l v}
  have hj : good l j := Nat.sInf_mem ⟨k,e⟩
  have eq := (available_spec l ht j (by omega)).mpr hj
  have eq' := congrArg (fun x => Nat.testBit x j) hz
  rw [Nat.testBit_mod_two_pow, decide_eq_true lt, eq] at eq'
  simp at eq'

private def value (n : ℕ) : ℕ := (0xd64b6025f5799c943879217d91f4592f868f78d8cd8395353dca3b58e355d24256635de24ad8249dc642d6a32d3a374ce48dbe2ed2e3658a2351236dde2c57e244c2284fe27d5a3acca2a5a63254e3e4fd3687b2c83941877218b90f89b4a8b7278850583724879148210e88f1e85716d4609c5e3440603c6a0c44a2040e08c56024e21748e1342617c2e1cc6f088551d8451041a0cca60541902804 >>> (n*10)) &&& 1023

private def run (n : ℕ) : List ℕ := (List.range (n+1)).map value

private theorem verified : ∀ i : Fin 124,
    (run i.val).getLastD 0 < 627 ∧ value (i.val+1) < 627 ∧
    (available (run i.val)).testBit (value (i.val+1)) = true ∧
    available (run i.val) % 2^(value (i.val+1)) = 0 := by decide +kernel

private theorem eq_run (n : ℕ) (hn : n ≤ 124) : terms n = run n := by
  induction n with
  | zero => rw [terms]; rfl
  | succ n ih =>
    have h := verified ⟨n, by omega⟩
    rw [terms, ih (by omega)]
    unfold run
    rw [List.range_succ (n := n+1), List.map_append, List.map_singleton]
    exact congrArg (fun x => run n ++ [x]) (correct _ h.1 _ h.2.1 h.2.2.1 h.2.2.2)

private theorem cover : ∀ k : Fin 301, semi k.val = true → k.val % 2 = 0 →
    ∃ n : Fin 125, value n.val = k.val := by decide +kernel

private theorem last (n : ℕ) : (run n).getLastD 0 = value n := by
  unfold run
  rw [List.range_succ, List.map_append, List.map_singleton]
  generalize (List.range n).map value = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih

theorem OMA.solution : OMA.R_oeis_a365861_R2_H2_R1.H1 := by
  intro k hk hs he
  obtain ⟨n, hn⟩ := cover ⟨k,by omega⟩ ((semi_spec k (by omega)).mpr hs) he
  exact ⟨n.val, by rw [eq_run n.val (by omega), last]; exact hn⟩
