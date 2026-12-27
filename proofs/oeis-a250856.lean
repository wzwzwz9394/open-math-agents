import OMAStatements.S_oeis_a250856

namespace OMAA250856Helpers
open OMA.S_oeis_a250856 Finset
abbrev R := Fin 5 → Fin 4
abbrev cell (a b c e : Fin 4) : Prop := Blk a b c e

instance (a b c e : Fin 4) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 4, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  let e : (Fin 5 → Fin (n+1) → Fin 4) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 4, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 4) → ℕ) :
    ∑ v, f v = ∑ x : Fin 4, ∑ w : Fin m → Fin 4, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, f ![x0, x1, x2, x3, x4] := by
  have last (g : (Fin 0 → Fin 4) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 4 → ℕ) := f 0 + f 1 + f 2 + f 3

lemma tot_eq (f : Fin 4 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_four f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  f ![x0, x1, x2, x3, x4] else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) then f ![x0, x1, x2, x3, x4] else 0) = _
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


-- Equal vectors of path counts share an index. Each step looks up the
-- remaining possibilities after reading a coordinate.
def index (r : R) :=
  let i0 := (0x9ca307bdcd6318b5294a4a5074a507318c52108418c6218c6218c620842100000000000000000000 >>> (5*(((r 4).val*4+(r 3).val)*4+(r 2).val))) % 32
  let i1 := (0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 >>> (7*(i0*4+(r 1).val))) % 128
  (0x8c99907088a19c81759aa3913f7792a0828f8663829f98746f97a28b3e728e9e5768564a5787764a57879b78336785961b1b1b1b1b421b1b1b42621b1b42627b6c8071506c9389645f8a9d7f316684954e5b4d3d4e7e693d4e7e946a28587d8d17171717173b1717173b5517173b556e323c2f26325d4b26325d7c4c1a41617a0f0f0f0f0f290f0f0f29480f0f29485a060606060613060606132406061324354451492a446b5e3738658352193f60792b362a202b5345202b5373461539546d0b0b0b0b0b220b0b0b223a0b0b223a4f1f251d141f402c141f405c2d0e27475908080808081c0808081c2e08081c2e4303030303030c0303030c1803030c18240a0d09070a1e10070a1e30120411213402020202020b0202020b1602020b1623010101010105010101050c0101050c1300000000000100000001030000010306 >>> (8*(i1*4+(r 0).val))) % 256

-- Each length has its own bit width. The pair gives its bit offset and width.
def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else
    let (p,b) := [(0,7), (1148,11), (2952,13), (5084,15), (7544,16), (10168,17), (12956,18)].getD (i-1) (0,0)
    ((0xf790b845a70103b4c05ad4b8d609aaa134b0891c100f422ed0ee7f3a392c880ab901aef8392811ca053434494215e3d10d09150067094a2f49f1023aa055cf22d80299f35700cde0183c043df148cc34f830fb06d302b980bc284fb0124801da60a0280fd0041000a9fc3bab125e83ca0065a017cb0995d17601a5e029b4085c87b140c88019a00be002dc006300224403d7c5fa015f002394067d013d40bc402b2004fc0ae601158026c0059600c8014f401fa404a101d4301de00aa40e100116c0278030b4050a0093800e9034500534014280210c05f70ac80154004e000ac001fa0079401d70085804a8010e001c2003ff0129c03570e1000a50017c0075c016e005e2011a00cf002b70048400bb801b302e8004d801280036c0079010e001c2003c000c60014a006b001740041002e000aa00270003f4051000950021c0038400cc00f00015f002c00094005d00094001000120001e0003900090005c00074007800100001600090000f000200001e9ca6a769c0e1b4685be3e88224f109af883e121c50987079033d51d21d279f0d0403ac3245e140a029af18c822d62197838a0477995268931c3018255306424daf869a81a7f099c456d61e7d2f9b0eb0cb3285d684aa6227407cb04e34122f08e303278200b144308b581f1e0eb50b66a0bb06ee8180209e28f16437120fa40daf869a81e2212d705008c7105be014c807cb02f043410181e061c94ac04980166506c1020b45748127c05b00410409e406f90eee02a540cf6188005b00182c05221b90062002d180a5c03f30b7c031c416f806b30299013e809ae05400574827d0093e02bf017b809583720063c01f481260078c03c6017a01ea00c4e02df0104005140dc8033301880093002ae09300222009f4042800f7009680428018801ea00e380690017c031000c7805b00152009a012600390010a006c007e001c0006800c4002d800b8003e0046000c8015000620013000e00034000e0001c518b3de6578b280540caad87e6946a071b24048263337dc3a7b86c082605a5136cf42f04598160a19d340116eb01c943e2228dd22a618c0245a0e02328830e41a7814061538103729e11ccb298229eb3e903a301dc022a2132011e00dd00ffc1474124e08e408810c8136e81a780cc20ad31ae10dee08da0e700df8088009ad060f177615d20b2808a806810d350c6306f5233811b80bdc079004fc149709ed067d0858031704430e7005f603f80b4b05f603b201b90d3506a505d8030d02770b2806b4063c03e40330030d02f9031705e2056a02d601c801ce018c0c400380026802ae0254024501dc042f033f01b9015500e703c601fa01e6017300e704980268018c015000b000c900b5008d0132011e010a008801b900fb00e70079006f0150008d0060004c00a100510029007e00420024001a003300150038002400100015000b000600018e3104293eebe3542eaede573e1c3c54606aa488416b030a2bcad6e6a1ca2cba6aa4d270a84180065f537b8cd42f10452473a0b531f0e1c50a1b93a1175c252c4ac07bc2044319c85990682d1e54c46388d7a11c6201c3608738124821fc24e04780c424f4c58986130aaa2a3032784830d7a1a2c228848806a226ac48a855508a20d202fa85aa072633f43c28591079e0b0443f84bf06ae0f700e4025d0c4e0c1c11a84a605aa083408a059106720af80d3816b09920ce4183820d038e06cc0d481a905aa0a8c0ca8111021003cc26481c702b205b40a78140022608340c800f5019e02640ed811d0226035c048820d02760384061807500fa01cc02f80af014a026c02d80e10122021c028804b015e0148020803300be00dc00f804b005a006c00a80230022008c00c800d001e00240028001a34caed97913056dc1a1b6c95664a2418cc47a842134819a0a323c0226105444b25a20d15e04d83aa1810a2045b2bc0c40d206682260e8c71232429411b0af054634819008984601b80c405962d11b58d2042020714597207a827611f8de04e01f81500a403c01da0c78d206402260eb05cc4882300ca0fa05502300d205405c81ea0bd062c1d212211805482201a409603f01361f40aa047c1960b90dc05402800f006e034819c0c8094046018809104482143200c805402a814809b046037015407a038016c19008c04401b80a40c804601c00c8046023010807405802a014006e064025011806202e02800b0050020019008802c02800e004c020016006805002000a005001c008001818eed7334850ac816b2455468c0e51ea406a294022e3a87e0ee1572c67811316035c618ab9422d0410c318025a44c850fa2784a4a513e2bc5508c1131f8398700dc1ea3c05c0b719a4d87d0c417637c5d8aa1863005089a122348660a8134210540a51163705a0a51181f45d0961041f83086d12c1cc338760c817c240840d817c2804d0f01a4330570a81402784c0ba1682583f0780f0320460821002003d0741201e0330640b42103706c0b81383c0640b4150230420800f0240460880e02403e0780c81803c0540a81202c0480701201e0300580c0120280480700c01401801c976b509b3264c911a343830203e7af1e3c74e5c386ed5a3464c58305cb972d58ad52a50a142850a14284e993264a912244889122408101f3e78f1e3c78e9d3a70e1c3870d9b3668d193060c162c58b152a54a952850a14284c993244891224488102040810203c78f1e3c70e1c3468c183060c162c58a1428509122448910204080e1c3860c183050a10204060c101 >>> (p + b*index r)) % 2^b) % 262144

abbrev B : ℕ := 268435457
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 7, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 262144 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 262144 := by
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

-- One weighted sum checks all 7 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 : Fin 4,
    transfer (pack tab) ![x0, x1, x2, x3, x4] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4] := by
  intro x0
  fin_cases x0 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 7) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 7 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 7 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 262144 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 7) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 7) : a i = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, tab i ![x0, x1, x2, x3, x4] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 7 r + 21 * tab 5 r + 35 * tab 3 r + 7 * tab 1 r = 7 * tab 6 r + 35 * tab 4 r + 21 * tab 2 r + tab 0 r := by
  have h : ∀ x0 x1 x2 x3 x4 : Fin 4,
      let r : R := ![x0, x1, x2, x3, x4]
      tab 7 r + 21 * tab 5 r + 35 * tab 3 r + 7 * tab 1 r = 7 * tab 6 r + 35 * tab 4 r + 21 * tab 2 r + tab 0 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

lemma recN (n : ℕ) : a (n + 7) + 21 * a (n + 5) + 35 * a (n + 3) + 7 * a (n + 1) = 7 * a (n + 6) + 35 * a (n + 4) + 21 * a (n + 2) + a n := by
  rw [tally 7 (by decide), tally 6 (by decide), tally 5 (by decide), tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 12311 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 63631 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 223933 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 626416 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 1499679 := (small 5 (by decide)).trans (by decide +kernel)
lemma v6 : a 6 = 3204951 := (small 6 (by decide)).trans (by decide +kernel)
lemma v7 : a 7 = 6279401 := (small 7 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 7 < n → (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  rintro (_|_|_|_|_|_|_|_|n) h <;> try omega
  have h := recN (n+1)
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 76 / 9 * (n : ℚ) ^ 6 + 1595 / 12 * (n : ℚ) ^ 5 + 28765 / 36 * (n : ℚ) ^ 4 + 31373 / 12 * (n : ℚ) ^ 3 + 155683 / 36 * (n : ℚ) ^ 2 + 10223 / 3 * (n : ℚ) + 1024 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 8
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+8) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 7 = 1 - 7 * X + 21 * X ^ 2 - 35 * X ^ 3 + 35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+8) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250856Helpers

open OMA.S_oeis_a250856 OMAA250856Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250856.main :=
  ⟨closed, gen, rec0⟩
