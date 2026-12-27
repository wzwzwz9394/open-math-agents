import OMAStatements.S_oeis_a250819

namespace OMAA250819Helpers
open OMA.S_oeis_a250819 Finset
abbrev R := Fin 8 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := blk a b c e

abbrev Edge (u v : R) : Prop := ∀ i : Fin 7, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  let e : (Fin 8 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := good)
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [← Fintype.card_subtype, Fintype.card_congr same, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, f ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  tot (fun x7 => if cell x6 (r 6) x7 (r 7) then
  f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) ∧ cell x6 (r 6) x7 (r 7) then f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Source: the digit extraction lemma in proofs/oeis-a250819.lean.
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (L : ℕ) (f : Fin L → ℕ), (∀ q, f q < B) →
    ∀ q : Fin L, (∑ i, f i * B ^ (i : ℕ)) / B ^ (q : ℕ) % B = f q
  | 0, _, _, q => q.elim0
  | L + 1, f, hf, q => by
    rw [Fin.sum_univ_succ]
    have hs : ∑ i : Fin L, f i.succ * B ^ ((i.succ : Fin (L + 1)) : ℕ) =
        B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hs]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ)) / B = ∑ i : Fin L, f i.succ * B ^ (i : ℕ) by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]]
      exact digit_sum B hB L (fun i => f i.succ) (fun i => hf i.succ) q


-- The index after each coordinate identifies prefixes giving identical tables on
-- all remaining coordinates. Each final entry packs the counts for lengths 1..5.
def packed (r : R) :=
  let i0 := (0x4e239447078dcd1b1685250730ca418820 >>> (5*(((r 0).val*3+(r 1).val)*3+(r 2).val))) % 32
  let i1 := (0x85e1a07867de19d6c671b19a60665819754f5953d448f4d23d140f38c18d3062c918a2462071850c0103002040 >>> (6*(i0*3+(r 3).val))) % 64
  let i2 := (0xcae2b1b8ac2e2afb8ab6a2aca8aaea2a998aa262a798a9626248988e262179881e61f79875b61c6d869961750a59429550a4d029240a45028f34a38d28c2ca2460081801c60050c0103002040 >>> (6*(i1*3+(r 4).val))) % 64
  let i3 := (0x46823e2c11f1208f87047c2823e03c1efde0f7cf07bd783ddb71ee9b8f72dc7b86e3db3246d592368c91b3648d8ad46c16a35eb51ae5a8d62946ad4a354a51a84c8d3a6469522344787a13c3d01e1e7cf0f3a6479c323cd991e68c8f30547972a3cb151e5090f2648791203c70a0034500182800b140048600203000e1800506002030008080 >>> (7*(i2*3+(r 5).val))) % 128
  let i4 := (0x5dae56e572b6eb95b55cad9ae56c572b5a895ab44ad4a2569d12b4a895a12cacf965674b2b36595992caca8ac24c561222b08f158468ac223f610dfb084fd8417ec203f60f9d307ae983c74c1dba60e5b3070d98376cc1ab360d19b064c582f545572a2ab551558a8aab54554a42aa12154e90aa648552a42a8cf95447caa13e5501f2a78d953a6ca9c3654d182a64c152e58a941e0098f0048780223c0101e0070a0034500182800b140048600203000e1800506002030008080 >>> (7*(i3*3+(r 6).val))) % 128
  let i5 := (0x2e0f015c780a43c04d1e0228f00e07804e3c0421601e8b00e85806c2c0281600f0b0188a00b650054280259400f8a005c5006e4c0762603a9301ce980de4c064260398f81c67c0e13e06d1f0338f81787c0d83406b1a033cd018c680b73406316030cb0172580ab2c0588e02b0701423809d1204c090228281a2340491a0220d00ec68064340221a030150174a80aa5404c2a01f9500bca8066200301001488008c40032200230c01006006c3002018017080088400302001208007040018101c1a03ded01ed680f5b40791a03a6d01e9540f42a0795503bea81ca540efa40765203a0901c0480e39c0704e036a701ad240d292064c503 >>> (7*(i4*3+(r 7).val))) % 128
  (0x28b04c2c76c08880549dd52751cc021001455eb2cec4e6068004d90b50ef1a681e6012d3e8290448006040487b60e7916a81a4010914f23dc3f60558041732cd89154018c00fdb9033cc51405e803c388075d0d2011f00e0ba019642f804440386120b6d11f815000d97762c4c46005280362d186270b8010800d85e70e001d6031c03429585a50a900f300c8899125c22703400314bcc8f70e3810e00b4a5b15cc276037002d1ddc40507a00bb00b450b0bf419102a802d11ac2b505e00a500b48d0134c244034802c46e08610d480fc00a883a120c220031802a11702a305a409c00a87e0114420802f402818f036306800a200a03c6094c1450240028381c6bd0af00d8009c3e90984148023c0270c0c1ea04580810098e701b6c2bc03480241bc03cf07300a800906b40ec41c002940240d7420f047807e008c4e80ac414f02140220c201e104240770088b91164424402d0021098c18f03a006e00846000ce418002340202ca055508980a8007856a0bf416c021c01e0ae01ad03ac069007822205940d0018c01e14402cb055007e00701f005140be016c01c27b44bf07a8096006c91b11941cc024001b0dec1ef03d4064006c231057c0c4016801b078413b02e0058006c40208fc11801b001a072012b02bc05400681b904840a901440191080249046006900601fa04ec0af01400180d381db03a005a005817803dc09101180161a94339055006c005428b05dc0be0138015057c0e702200420054155038408501040150cc01c703700540050150037408200fc01407d411d024803f004c141033407600e401315a82a3046005a00482d606540c4012c0120a6817702e0048004822204ec0a0010801204a00c301cc038004811e02f407000dc012048c0b901a8033004410f02bc06600c801110bc20d0370048003c1b903fc08200d800f039c099016c02d003c0c9021c05200a800f0798113022003600380d8023c05500a800e02e807d013002700380ab01cc046009000d06300e101c002d0030150030c06400a800c02c00750118023003009c01a4040008400c023405f00e801e002c13202bc058009000a022005b00dc01c002807e0154034006c00a015803b0098016002803800ac01f005000a06e40e1019002400240e7021c046007800901e405100c4019002406f012c02e006000900cc0270070012002406001040280054008009001d005800f002005100dc0220048007007c019004c00d001c07e012c0280048006010802d007000f001801a0054010002c00600cc023005800c0014015004400d0024005009001900400090010010003400a001c004005400f0028006000c00b0024007001400300180050010003000800100040010004001 >>> (70 * i5)) % 2^70

def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else (packed r >>> ((i-1)*14)) % 16384

abbrev B : ℕ := 107495425
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 5, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 16384 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 16384 := by
      apply sum_le_sum
      intro t _
      split
      · exact (bound _ _).le
      · simp
    _ < B := by simp [B, R]

lemma pack_push (r : R) : push (pack tab) r = pack (fun i => push (tab i)) r := by
  unfold push pack
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

-- One weighted sum checks all 5 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5, x6, x7] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  intro x0 x1
  fin_cases x0 <;> fin_cases x1 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 5) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 5 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 5 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 16384 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 5) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 5) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 5 r + 10 * tab 3 r + 5 * tab 1 r = 5 * tab 4 r + 10 * tab 2 r + tab 0 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6, x7]
      tab 5 r + 10 * tab 3 r + 5 * tab 1 r = 5 * tab 4 r + 10 * tab 2 r + tab 0 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)

lemma recN (n : ℕ) : a (n + 5) + 10 * a (n + 3) + 5 * a (n + 1) = 5 * a (n + 4) + 10 * a (n + 2) + a n := by
  rw [tally 5 (by decide), tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 41112 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 131455 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 315561 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 641571 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 1167796 := (small 5 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  rintro (_|_|_|_|_|_|n) h <;> try omega
  have h := recN (n+1)
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (41112 - 74105 * X + 69406 * X ^ 2 - 32804 * X ^ 3 + 6561 * X ^ 4) := by
  have den : (1-X : PowerSeries ℚ) ^ 5 = 1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4 - X ^ 5 := by ring
  rw [den]
  ext (_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+6) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250819Helpers

open OMA.S_oeis_a250819 OMAA250819Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250819.main :=
  ⟨gen, rec0⟩
