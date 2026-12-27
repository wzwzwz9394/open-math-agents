import OMAReductions.R_mo_105865_R1_H2_R1

-- Step mo-105865.R1.H2.R1.H2: hypothesis H2 of reduction mo-105865.R1.H2.R1
-- Credit: @EugeneDraitsev


-- The residue algebra has Hilbert function (1, 6, 17, 31, 49, 50, 21).
-- We do not assume that a lift respects the grading, or that its base is
-- unramified. Recenter the generators by translations at each power of the
-- maximal ideal. In the new coordinates the square of the quadric detects
-- twice the basis element with index 96. Two other families of relations
-- prevent lower-degree terms from appearing in the next layer.
-- Finally descend to a finitely generated subring and localize there, so
-- the Krull intersection argument works over an arbitrary local base.


/-!
A finite obstruction over the prime field.  The quadratic relation was suggested
by Jelisiejew, Pathologies on the Hilbert scheme of points, Example 5.5.
Here we use the truncation
   x^5 = 0 (all pure x monomials of degree five),
   y_i² = 0, y₀ y₁ y₂ = 0, ∑ x_i y_i = 0.
The tables below encode ordinary small lists.  The subsequent finite checks
verify their mathematical properties in the kernel.
-/

namespace SixVariables

abbrev F := ZMod 2
abbrev K := Fin 175
abbrev G := Fin 6
abbrev T := Fin 3
abbrev Word := List G
abbrev W4 := Fin 15
abbrev W5 := Fin 21

def xx (i : T) : G := ⟨i.val, by omega⟩
def yy (i : T) : G := ⟨i.val + 3, by omega⟩

-- Slots 0 through 5 in a word denote x₀, x₁, x₂, y₀, y₁, y₂.
-- A word uses three bits per letter, starting at the low end, with
-- the letter stored as its index plus one. Zero terminates the word.
-- Basis words are listed by degree and then lexicographically.
-- Eliminate x₀ y₀ using the quadric. For y-degree two, identify
-- yᵢ yⱼ with xₖ t for the remaining index k, choosing the least
-- index dividing the resulting x-monomial to encode that pair.
def takeW : ℕ → ℕ → Word
  | 0, _ => []
  | n+1, v => if v = 0 then [] else Fin.ofNat 6 (v % 8 - 1) :: takeW n (v / 8)

def rep (j : K) : Word :=
  takeW 6 ((0x356dbd1b6ec6dbd5b6b46dad5b4b46d2d5a4b4692d524b4492d5b6756d1d5a475491d5b275689d52275649d512752491ab6c68db1636c66db15b6c46db1ab6868da19b6856da11b686ad21a34866d215b4846d21aa48689219a48569211a4864921524844921ab6466d915b646ad119b4456d11aa44669115a446491152446ac919b2456c91aa24668915a246489152246a491992456491912454491892452490356c0d1b02c6c0cdb02b6c08db01b6c0d5a034680cda02b6808da01b680d52034480cd202b4808d201b480c9202a48089201a480492035640cd902b6406d9035440cd102b4406d1032440a9101a440491035240cc902b2406c9032240a8901a240489031240a490192404490092401ab0068c01630066c015b0046c00db006a801a200668015a0046800da0064801520044800d20024801a90066401590036401910054400d10024401890052400c9002240049000d40034000b00033000ac00230006c0032000a80022000680012000c400290006400110002400060001400040000c0002000040000 >>> (18*j.val)) % 262144)

def wt (j : K) : ℕ := (rep j).length

def pw4 (i : W4) : Word :=
  takeW 4 ((0x6db6da6d26924926d96d16914916c9689489649449249 >>> (12*i.val)) % 4096)

def pw5 (i : W5) : Word :=
  takeW 5 ((0x36db6db4db49b4934924924db65b68b69169229245b64b68969129225b24b4494892c9251249249 >>> (15*i.val)) % 32768)

-- Two bytes encode up to two output indices, again offset by one.
-- Multiplication by a generator is recorded by columns and also by
-- rows. adjOK checks that the two descriptions are transposes.
def pairK (v : ℕ) : List K :=
  if v = 0 then [] else if v < 256 then [Fin.ofNat 175 (v - 1)]
    else [Fin.ofNat 175 (v % 256 - 1), Fin.ofNat 175 (v / 256 - 1)]

def col (g : G) (j : K) : List K :=
  pairK ((0xaf00ae00000000000000ac00ab00000000000000aa00a900000000000000a800a7000000a600a50000000000a40000000000a30000000000a2000000a10000000000a000000000009f0000009e00000000009d0000009c0000009b0000000000000000009a00990097000000000000009400930092000000000000008f008e008d0000008a008900880085000000000082008100000000007f007e0000007c007b0079000000000077007600000074007300710000006f006e006c006a000000000000000000680067006500000000000000610060005f0000005b005a00590055000000000050004f0000004c004b00480000004400430040003c000000000000000000370036003400000030002f002e002a0000002500240021001d00000018001700150011000c000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af000000ad0000000000ac000000ae0000000000aa000000ab0000000000a8000000a900a6000000a7000000a40000000000a30000000000a2000000a10000000000a000000000009f0000009e00000000009d0000009c0000009b0000000000000000009a00000098009600000000009400000099009100000000008f00000093008c008a0000008e0087008400000082000000800000007f0000007d007c0000007a007800000077000000750074000000720070006f0000006d006b0069000000000000006800000066006400000000006100000067005e005b0000006000580054000000500000004e004c0000004a0047004400000042003f003b0000000000000037000000350033003000000036002d00290025000000230020001c00180000001600140010000b000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae00ad00000000000000ab00ae00000000000000a900ab00000000000000a700a9000000a500a70000000000ac00af000000aa00ac000000a800aa00a600a8000000a300a4000000a200a300a100a20000009f00a0009e009f009c009d000000000000009900980000009500000000009300990000009000000000008e00930000008b0089008e00000086008300000094009a97910000008f0094928c008a008f8d8788840000007f0082817d007c007f7e7a7b7800740077767273706e6b000000000000006700660000006300000000006000670000005d005a0060000000570053000000610068655e005b00615f585954004c00504f4a4b47433f0000000000000036003500000032002f00360000002c002800300037342d2e2924200017001600000013000f1510000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000af00ae00ad00000000000000ac00ab00000000000000aa00a900000000000000a800a700000000000000000000000000a40000000000a30000000000a2000000000000000000a000000000009f0000000000000000009d000000000000000000000000009a009900980097009600950000009400930092009100900000008f008e008d008c008b0000008800870086000000000082008100800000007f007e007d0000007b007a0000000000770076007500000073007200000000006e006d000000000000006800670066006500640063006200610060005f005e005d005c005900580057005600520050004f004e004d004b004a00490046004300420041003e003a0037003600350034003300320031002e002d002c002b0027002400230022001f001b0015001400130012000e000a000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac00ab00ae00000000000000aa00a900000000000000a800a700000000000000a600a500000000000000000000000000a30000000000a20000000000a10000000000000000009f00000000009e0000000000000000009c0000000000000000000000000094009300990092009100900000008f008e008d008c008b0000008a0089008800870086000000850084008300000000007f007e007d0000007c007b007a0000007900780000000000740073007200000071007000000000006c006b000000000000006100600067005f005e005d005c005b005a005900580057005600550054005300520051004c004b004a004900480047004600450040003f003e003d00390030002f0036002e002d002c002b002a002900280027002600210020001f001e001a00110010000f000e000d0009000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000a400ac00af00000000000000a300aa00000000000000a200a800000000000000a100a600000000000000000000000000a000000000009f00000000009e0000000000000000009d00000000009c0000000000000000009b00000000000000000000000000820094009a0081008097910000007f008f007e007d928c0000007c008a007b007a8d87000000790078888400000000007700760075000000740073007200000071007000000000006f006e006d0000006c006b00000000006a0069000000000000005000610068004f004e655e004d004c005b004b004a5f5800490048004759540046004500440043004200410040003f003e003d003c003b003a0039003800250030003700240023342d0022002100202e29001f001e001d001c001b001a0019000c000b1510000a000900080002 >>> (16*(175*g.val+j.val))) % 65536)

def row (g : G) (j : K) : List K :=
  pairK ((0x960095000000910090008c008b00870086008400830080007d007a0078007500720070006d006b0069006400630000006200000000005e005d005c000000000058005700560000000000540053005200000000005100000000004e004d0000004a0049000000470046000000450000004200410000003f003e0000003d0000003b003a000000390000003800000033003200000031000000000000002d002c002b0000000000000029002800270000000000000026000000000000000000230022000000000020001f00000000001e000000000000001c001b00000000001a0000000000000019000000000000000000140013000000120000000000000010000f000e000000000000000d0000000000000000000b000a000000000009000000000000000800000000000000000006000500000004000000000000000300000000000000000002000000000000000000010000000000000000000000000097009000950092008b008d008600880083008500000081007e007b0079007600730071006e006c006a0065005d0063000000620000005f00570000005c00000059005300000056000000550000000000520000000000510000004f0000004d004b000000490048000000460000004500430000004100400000003e0000003d003c0000003a00000039000000380034002c00320000003100000000002e00280000002b00000000002a0000000000270000000000000026000000000000002400000022000000210000001f00000000001e00000000001d0000001b00000000001a00000000000000190000000000000015000f00130000001200000000001100000000000e000000000000000d000000000000000c0000000a0000000000090000000000000008000000000000000700000005000000040000000000000003000000000000000000020000000000000000000100000000000000000000008097910096817d928c7e7a8d877b788884007900850075767273700071006d6e6b006c0069006a0000004e655e0064004d000000624f4a5f580049004d005c4b47595400460049005600480055004500460052000000450051004200410000433f003e00410040003d003e0000003d003b003a0000003c0039003a0000003900000038000000000038000000000023342d0033002200000031000024202e29001f0022002b00000021002a001e001f002700000000001e002600000000001c001b00000000001d001a001b00000000001a000000000000001900000000000000190000000000000000000000000000000b15100014000a000000120000000c00110009000a000e000000000009000d000000000000000800000000000000080000000000000000000000000000000000070006000200000004000000000002000300000000000000000000000000000000000000010000000000000000009a0099009800940093008f008e008a0089000000000082007f007c0000007700740000006f0000000000680067006600650064006300610060005f005e005d005b005a005900580057000000000055005400530000000000000050004f004e004c004b004a0000004800470000000000440043004200000040003f000000000000003c003b000000000000000000370036003500340033003200310030002f002e002d002c002b00000000002a002900280027000000000000002600000025002400230022000000210020001f00000000001e00000000001d001c001b00000000001a00000000000000190000000000180017001600150014001300120000000000110010000f000e000000000000000d00000000000c000b000a000000000009000000000000000800000000000000000000000700060005000400000000000000030000000000000002000000000000000000000001000000000000000000980000009a009900940093008f008e008a008900000082007f007c0000007700740000006f00000000006600000000000000000068006700650064006300610060005f005e005d005b005a0059005800570055005400530000000000000050004f004e004c004b004a004800470000000000000044004300420040003f000000000000003c003b0000000000000035000000000000000000000037003600340033003200310030002f002e002d002c002b002a00290028002700260000000000000000002500240023002200210020001f001e0000000000000000001d001c001b001a00000000000000190000000000160000000000000000000000180017001500140013001200110010000f000e000d0000000000000000000c000b000a0009000000000000000800000000000000000000000000000000000700060005000400030000000000000002000000000000000000000001000000000098000000000099000000930000008e000000890000009a0094008f008a0082007f007c00770074006f00660000000000630000000000670000005d00630000006000000057005d0000005a00000053005700000000005300000068006500640061005f005e005b00590058005500540050004f004e004c004b004a004800470044004300420040003f003c003b003500000000003200000000000000360000002c003200000000002f00000028002c000000000000002800000000000000370034003300310030002e002d002b002a002900270026002500240023002200210020001f001e001d001c001b001a0019001600000000001300000000000000170000000f0013000000000000000f000000000000001800150014001200110010000e000d000c000b000a00090008000000000000000500000000000000000005000000000000000700060004000300020000000000000000000000010000 >>> (16*(175*g.val+j.val))) % 65536)

def checkN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checkN f n

lemma fromN {f : ℕ → Bool} {n : ℕ} (h : checkN f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkN, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    · exact ih h.2 h'

def allF {n : ℕ} [NeZero n] (f : Fin n → Bool) :=
  checkN (fun i => f (Fin.ofNat n i)) n

lemma fromF {n : ℕ} [NeZero n] {f : Fin n → Bool} (h : allF f = true)
    (i : Fin n) : f i = true := by
  have e : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact e ▸ (show f (Fin.ofNat n i.val) = true from fromN h i.val i.isLt)

def reach : Word → List K
  | [] => [0]
  | g :: w => (reach w).flatMap (col g)

def twins (l : List K) : Bool :=
  match l with
  | [] => true
  | [a,b] => a == b
  | _ => false

def eq2 (l r : List K) : Bool :=
  l == r || l == r.reverse || (twins l && twins r)

set_option maxHeartbeats 800000 in
lemma reachOK : allF (fun k : K => reach (rep k) == [k]) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma commuteOK : allF (fun g : G => allF (fun h : G => allF (fun j : K =>
    eq2 ((col g j).flatMap (col h)) ((col h j).flatMap (col g))))) = true := by
  decide +kernel

def distinct (l : List K) : Bool :=
  match l with
  | [] | [_] => true
  | [a,b] => a != b
  | _ => false

def adj (g : G) (j : K) : Bool :=
  distinct (col g j) && distinct (row g j) &&
    (col g j).all (fun k => (row g k).contains j) &&
    (row g j).all (fun k => (col g k).contains j && wt k + 1 == wt j)

set_option maxHeartbeats 2000000 in
lemma adjOK : allF (fun g : G => allF (adj g)) = true := by decide +kernel

end SixVariables

namespace SixVariables

lemma dist_ok (l : List K) (h : distinct l = true) : l.Nodup := by
  match l with
  | [] => simp
  | [_] => simp
  | [a,b] => simpa [distinct] using h
  | a::b::c::l => simp [distinct] at h

lemma adj_ok (g : G) (j : K) :
    (col g j).Nodup ∧ (row g j).Nodup ∧
    (∀ k ∈ col g j, j ∈ row g k) ∧ (∀ k ∈ row g j, j ∈ col g k ∧ wt k + 1 = wt j) := by
  have a : adj g j = true := fromF (fromF adjOK g) j
  simp only [adj, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at a
  exact ⟨dist_ok _ a.1.1.1, dist_ok _ a.1.1.2, a.1.2, a.2⟩

lemma row_deg {g : G} {j k : K} (h : k ∈ row g j) : wt k + 1 = wt j :=
  ((adj_ok g j).2.2.2 k h).2

lemma row_mem (g : G) (j k : K) : j ∈ row g k ↔ k ∈ col g j :=
  ⟨fun h => ((adj_ok g k).2.2.2 j h).1, (adj_ok g j).2.2.1 k⟩

lemma sumL_apply {α R : Type} [AddCommMonoid R] (l : List α) (v : α → K → R) (k : K) :
    (l.map v).sum k = (l.map fun i => v i k).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

lemma flatSum {α β R : Type} [AddCommMonoid R] (l : List α) (f : α → List β) (v : β → R) :
    ((l.flatMap f).map v).sum = (l.map fun i => ((f i).map v).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

def unitVec {A : Type} [Zero A] [One A] (i : K) : K → A :=
  fun k => if i = k then 1 else 0

def e (i : K) : K → F := unitVec i

lemma vec_split {A : Type} [CommRing A] (v : K → A) :
    ∑ i : K, v i • unitVec i = v := by
  funext k
  simp [Finset.sum_apply, Pi.smul_apply, unitVec]

def op (g : G) : Module.End F (K → F) where
  toFun v k := ((row g k).map v).sum
  map_add' v w := by funext k; exact List.sum_map_add
  map_smul' c v := by funext k; exact List.sum_map_mul_left _ v c

lemma op_at (g : G) (v : K → F) (k : K) : op g v k = ((row g k).map v).sum := rfl

lemma op_e (g : G) (j : K) : op g (e j) = ((col g j).map e).sum := by
  funext k
  rw [op_at, sumL_apply, ← List.sum_toFinset _ (adj_ok g k).2.1,
    ← List.sum_toFinset _ (adj_ok g j).1]
  unfold e unitVec
  simp [row_mem]

lemma applyCol (g : G) (l : List K) :
    op g (l.map e).sum = ((l.flatMap (col g)).map e).sum := by
  rw [map_list_sum, List.map_map, flatSum]
  simp only [Function.comp_def, op_e]

lemma twins_ok (l : List K) (h : twins l = true) : (l.map e).sum = 0 := by
  match l with
  | [] => rfl
  | [_] => simp [twins] at h
  | [a,b] =>
    have : a = b := by simpa [twins] using h
    subst b
    funext k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pi.add_apply, Pi.zero_apply]
    have zero : ∀ z : F, z + z = 0 := by decide
    exact zero _
  | _::_::_::_ => simp [twins] at h

lemma eq2_ok (l r : List K) (h : eq2 l r = true) : (l.map e).sum = (r.map e).sum := by
  simp only [eq2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h|h)|⟨a,b⟩
  · rw [h]
  · rw [h, List.map_reverse, List.sum_reverse]
  · rw [twins_ok l a, twins_ok r b]

lemma op_comm (g h : G) : Commute (op g) (op h) := by
  have h0 (j : K) : op g (op h (e j)) = op h (op g (e j)) := by
    rw [op_e h, op_e g j, applyCol, applyCol]
    exact eq2_ok _ _ (fromF (fromF (fromF commuteOK h) g) j)
  change op g * op h = op h * op g
  apply LinearMap.ext
  intro v
  have split : v = ∑ i : K, v i • e i := (vec_split v).symm
  rw [split, Module.End.mul_apply, Module.End.mul_apply]
  simp only [map_sum, map_smul, h0]

def action (w : Word) : Module.End F (K → F) := (w.map op).prod

lemma act_comm (v w : Word) : Commute (action v) (action w) := by
  apply Commute.list_prod_left
  intro f hf
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
  apply Commute.list_prod_right
  intro u hu
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hu
  exact op_comm g h

lemma reaches (w : Word) : action w (e 0) = ((reach w).map e).sum := by
  induction w with
  | nil => simp [action, reach]
  | cons a t ih =>
    change ((op a) * action t) (e 0) = _
    rw [Module.End.mul_apply, ih, applyCol, reach]

lemma act_reps (i : K) : action (rep i) (e 0) = e i := by
  have r : reach (rep i) = [i] := beq_iff_eq.mp (fromF reachOK i)
  rw [reaches, r]
  simp

def tab (i j : K) : K → F := action (rep i) (e j)

lemma tab_comm (i j k : K) : tab i j k = tab j i k := by
  have h := (act_comm (rep i) (rep j)).eq
  have p := DFunLike.congr_fun h (e 0)
  rw [Module.End.mul_apply, Module.End.mul_apply, act_reps, act_reps] at p
  exact congrFun p k

lemma tab_unit (i j : K) : tab i 0 j = if i = j then 1 else 0 := by
  rw [tab, act_reps]
  rfl

lemma act_expand (w : Word) (v : K → F) (l : K) :
    action w v l = ∑ j : K, v j * action w (e j) l := by
  have eq := congrArg (fun u => action w u l) (vec_split v)
  rw [← eq, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, e]

lemma tab_assoc (i j k l : K) :
    ∑ m, tab i j m * tab k m l = ∑ m, tab i k m * tab j m l := by
  have h := DFunLike.congr_fun (act_comm (rep k) (rep j)).eq (e i)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  have u := congrFun h l
  rw [act_expand (rep k), act_expand (rep j) (action (rep k) (e i))] at u
  change (∑ m : K, tab j i m * tab k m l) = (∑ m : K, tab k i m * tab j m l) at u
  simp only [tab_comm j i, tab_comm k i] at u
  exact u

end SixVariables

namespace SixVariables

structure Model (A : Type) [CommRing A] where
  v : K → A
  d : K → K → K → A
  symm : ∀ i j k, d i j k = d j i k
  assoc : ∀ i j k l, ∑ m, d i j m * d k m l = ∑ m, d i k m * d j m l
  unit : ∀ i j, ∑ m, d i m j * v m = if i = j then 1 else 0

section
variable {A : Type} [CommRing A] (t : Model A)

def prodV (x y : K → A) (l : K) := ∑ i, ∑ j, x i * y j * t.d i j l

lemma prodC (x y : K → A) : prodV t x y = prodV t y x := by
  ext l
  unfold prodV
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [t.symm j i, mul_comm (x j)]

lemma prodOne (x : K → A) : prodV t x t.v = x := by
  funext l
  have step (i : K) :
      ∑ j, x i * t.v j * t.d i j l = x i * (if i = l then 1 else 0) := by
    rw [← t.unit, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [prodV, step]

lemma expandProd (x y z : K → A) (l : K) :
    prodV t (prodV t x y) z l =
    ∑ i, ∑ j, ∑ k, x i * y j * z k * ∑ m, t.d i j m * t.d k m l := by
  have f (i j k m : K) :
      x i * y j * t.d i j m * z k * t.d m k l =
      x i * y j * z k * (t.d i j m * t.d k m l) := by
    rw [t.symm m k]; ring
  unfold prodV
  simp only [Finset.sum_mul, Finset.mul_sum, f]
  conv_lhs =>
    arg 2; ext m
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext m
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

lemma prodA (x y z : K → A) :
    prodV t (prodV t x y) z = prodV t x (prodV t y z) := by
  rw [prodC t x (prodV t y z), prodC t x y]
  funext l
  rw [expandProd, expandProd]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [t.assoc i k j l]
  ring

lemma prodAdd (x y z : K → A) :
    prodV t (x+y) z = prodV t x z + prodV t y z := by
  funext l
  simp only [prodV, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma prodScal (r : A) (x y : K → A) : prodV t (r • x) y = r • prodV t x y := by
  funext l
  simp only [prodV, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

structure Space where
  obj : K → A
  tag : t.v = t.v := rfl

def toV : Space t ≃ (K → A) where
  toFun x := x.obj
  invFun v := ⟨v,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance spAdd : AddCommGroup (Space t) := (toV t).addCommGroup
noncomputable instance spMod : Module A (Space t) := Equiv.module A (toV t)

noncomputable instance spRing : CommRing (Space t) where
  one := ⟨t.v,rfl⟩
  mul x y := ⟨prodV t x.obj y.obj,rfl⟩
  mul_comm x y := (toV t).injective (prodC t x.obj y.obj)
  mul_assoc x y z := (toV t).injective (prodA t x.obj y.obj z.obj)
  mul_one x := (toV t).injective (prodOne t x.obj)
  one_mul x := (toV t).injective ((prodC t _ _).trans (prodOne t x.obj))
  left_distrib x y z := (toV t).injective
    ((prodC t x.obj (y.obj+z.obj)).trans ((prodAdd t _ _ _).trans
      (congrArg₂ (· + ·) (prodC t y.obj x.obj) (prodC t z.obj x.obj))))
  right_distrib x y z := (toV t).injective (prodAdd t x.obj y.obj z.obj)
  zero_mul x := (toV t).injective (show prodV t 0 x.obj = 0 by ext; simp [prodV])
  mul_zero x := (toV t).injective (show prodV t x.obj 0 = 0 by ext; simp [prodV])

noncomputable instance spAlg : Algebra A (Space t) :=
  Algebra.ofModule
    (fun r x y => (toV t).injective (prodScal t r x.obj y.obj))
    (fun r x y => by
      rw [mul_comm x, mul_comm x y]
      exact (toV t).injective (prodScal t r y.obj x.obj))

noncomputable def coords : Space t ≃ₗ[A] (K → A) where
  toEquiv := toV t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxRecDepth 4096 in
lemma coords_mul (x y : Space t) :
    coords t (x * y) = prodV t (coords t x) (coords t y) := Eq.refl (prodV t x.obj y.obj)

lemma coords_one : coords t 1 = t.v := rfl

end

end SixVariables

namespace SixVariables

def gen (g : G) : K := ⟨g.val + 1, by omega⟩

lemma rep_gen (g : G) : rep (gen g) = [g] := by
  have t : allF (fun u : G => rep (gen u) == [u]) = true := by decide +kernel
  exact beq_iff_eq.mp (fromF t g)

lemma rep_zero : rep 0 = [] := by decide +kernel

lemma tab_gen (g : G) (j : K) : tab (gen g) j = op g (e j) := by
  simp [tab, rep_gen, action]

def wordVal {B : Type} [CommRing B] (z : G → B) (w : Word) : B := (w.map z).prod

lemma word_cons {B : Type} [CommRing B] (z : G → B) (g : G) (w : Word) :
    wordVal z (g :: w) = z g * wordVal z w := by simp [wordVal]

lemma word_add {B : Type} [CommRing B] (z : G → B) (v w : Word) :
    wordVal z (v ++ w) = wordVal z v * wordVal z w := by simp [wordVal]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def red (h : A →+* F) (u : B ≃ₗ[A] (K → A)) (b : B) : K → F := fun l => h (u b l)

structure Seed (h : A →+* F) (B : Type) [CommRing B] [Algebra A B] where
  u : B ≃ₗ[A] (K → A)
  u1 : red h u 1 = e 0
  umul : ∀ (x y : B) (l : K), red h u (x*y) l =
    ∑ i, ∑ j, red h u x i * red h u y j * tab i j l

structure Frame (h : A →+* F) (B : Type) [CommRing B] [Algebra A B] extends Seed h B where
  z : G → B
  exactBasis : ∀ j, u (wordVal z (rep j)) = unitVec j

variable {h : A →+* F}

lemma seedModel (t : Model A) (hv : ∀ i, h (t.v i) = if i = 0 then 1 else 0)
    (hd : ∀ i j k, h (t.d i j k) = tab i j k) : Nonempty (Seed h (Space t)) := by
  refine ⟨coords t, ?_, ?_⟩
  · funext i
    rw [red, coords_one, hv]
    simp [e, unitVec, eq_comm]
  · intro x y l
    unfold red
    rw [coords_mul]
    simp only [prodV, map_sum, map_mul, hd]

lemma red_single (u : B ≃ₗ[A] (K → A)) (x : B) (j : K)
    (a : u x = unitVec j) : red h u x = e j := by
  funext k
  simp [red, a, unitVec, e, apply_ite h]

lemma red_gmul (s : Seed h B) {x : B} (g : G) (hx : red h s.u x = e (gen g))
    (y : B) : red h s.u (x*y) = op g (red h s.u y) := by
  funext l
  rw [s.umul, hx]
  have h0 (r : K → F) : ∑ i, ∑ j, e (gen g) i * r j * tab i j l =
      ∑ j, r j * tab (gen g) j l := by
    rw [Finset.sum_comm]
    simp [e, unitVec, ite_mul]
  rw [h0]
  have hl := act_expand (rep (gen g)) (red h s.u y) l
  rw [rep_gen] at hl
  simp only [action, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hl
  simp only [tab_gen]
  exact hl.symm

lemma red_word (s : Seed h B) (z : G → B) (hz : ∀ g, red h s.u (z g) = e (gen g))
    (w : Word) : red h s.u (wordVal z w) = action w (e 0) := by
  induction w with
  | nil => simpa [wordVal, action] using s.u1
  | cons g w ih =>
    rw [word_cons, red_gmul s g (hz g), ih]
    change _ = (op g * action w) (e 0)
    rfl

lemma local_unit [IsLocalRing A] (h : A →+* F) {a : A} (ha : h a ≠ 0) : IsUnit a := by
  have e1 : a ∉ RingHom.ker h := ha
  rwa [IsLocalRing.ker_eq_maximalIdeal h (ZMod.ringHom_surjective h),
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at e1

lemma basis_change [IsLocalRing A] (h : A →+* F) (u : B ≃ₗ[A] (K → A)) (v : K → B)
    (hv : ∀ j, red h u (v j) = e j) :
    ∃ w : B ≃ₗ[A] (K → A), (∀ j, w (v j) = unitVec j) ∧ (∀ b, red h w b = red h u b) := by
  classical
  let M : Matrix K K A := Matrix.of fun i j => u (v j) i
  have hm (i j : K) : h (M i j) = if j = i then 1 else 0 := congrFun (hv j) i
  have hM : h.mapMatrix M = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hm, Matrix.one_apply]
    simp [eq_comm]
  have hd : IsUnit M.det := local_unit h (by rw [RingHom.map_det, hM, Matrix.det_one]; exact one_ne_zero)
  let L := Matrix.toLinearEquiv' M ((Matrix.isUnit_iff_isUnit_det M).mpr hd).invertible
  have le (r : K → A) (i : K) : L r i = ∑ j, M i j * r j := by
    change (L : Module.End A (K → A)) r i = _
    dsimp only [L]
    rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply]
    rfl
  refine ⟨u.trans L.symm, ?_, ?_⟩
  · intro j
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    funext k
    rw [le]
    simp [unitVec, M]
  · intro b
    funext i
    let r := L.symm (u b)
    have em : u b = L r := (L.apply_symm_apply _).symm
    change h (r i) = h (u b i)
    conv_rhs => rw [em, le, map_sum]
    simp [map_mul, hm, ite_mul]

lemma build_frame [IsLocalRing A] (s : Seed h B) (z : G → B)
    (hz : ∀ g, red h s.u (z g) = e (gen g)) : ∃ f : Frame h B, f.z = z := by
  have hb (j : K) : red h s.u (wordVal z (rep j)) = e j :=
    (red_word s z hz (rep j)).trans (act_reps j)
  obtain ⟨w, hw, hr⟩ := basis_change h s.u (fun j => wordVal z (rep j)) hb
  refine ⟨⟨⟨w, (hr 1).trans s.u1, ?_⟩, z, hw⟩, rfl⟩
  intro x y l
  simp only [hr, s.umul]

lemma init_frame [IsLocalRing A] (s : Seed h B) : Nonempty (Frame h B) := by
  have ep (g : G) : red h s.u (s.u.symm (unitVec (gen g))) = e (gen g) :=
    red_single s.u _ _ (s.u.apply_symm_apply _)
  obtain ⟨f,_⟩ := build_frame s _ ep
  exact ⟨f⟩

def bas (f : Frame h B) (j : K) := wordVal f.z (rep j)

lemma bas_at (f : Frame h B) (j i : K) : f.u (bas f j) i = if j = i then 1 else 0 := by
  rw [bas, f.exactBasis]
  rfl

lemma bas_gen (f : Frame h B) (g : G) : bas f (gen g) = f.z g := by
  simp [bas, rep_gen, wordVal]

lemma bas_zero (f : Frame h B) : bas f 0 = 1 := by simp [bas, rep_zero, wordVal]

lemma gen_red (f : Frame h B) (g : G) : red h f.u (f.z g) = e (gen g) :=
  red_single f.u _ _ (by rw [← bas_gen f g]; exact f.exactBasis _)

lemma split_sum (f : Frame h B) (x : B) : ∑ j, f.u x j • bas f j = x := by
  apply f.u.injective
  simp only [map_sum, map_smul, bas, f.exactBasis, vec_split]

end
end SixVariables

namespace SixVariables

/-!
The linear systems on the successive residue layers.
Indices 0 to 2 are the residual squares, 3 the triple product,
4 to 24 the pure quintics, 25 the class of two and 26 the constant term.
Each certificate entry gives a row and a positive elimination level.
-/

abbrev N := Fin 27
abbrev Cell := N × K
abbrev Code := Fin 64

def sq (j : K) : Bool := j == 7 || j == 12 || j == 17
def even4 (j : K) : Bool := j == 55 || j == 60 || j == 64 || j == 80 || j == 85 || j == 97
def opp (i : T) : K := Fin.ofNat 175 (23 - i.val)
def link (r : W4) (i : T) : W5 :=
  Fin.ofNat 21 ((0x149ba726ca2c8c1707a9cd4b58862ceb519282a0e4398652088308820 >>> (5*(3*r.val+i.val))) % 32)
def wing (i : W5) : N := ⟨i.val + 4, by omega⟩
def small (i : T) : N := ⟨i.val, by omega⟩
def line (i : N) (g : G) (j : K) : List Cell := (row g j).map (fun k => (i,k))
def linesq (i : T) (j : K) : List Cell :=
  (row (xx i) j).flatMap (line (small i) (xx i))

def eqS (j : K) : List Cell :=
  if wt j ≤ 4 ∧ even4 j = false then
    linesq 0 j ++ linesq 1 j ++ linesq 2 j ++ (if j = 96 then [(25,0)] else [])
  else []
def eqT (i : T) (j : K) : List Cell :=
  if wt j ≤ 3 then line 3 (xx i) j ++ (if j = opp i then [(26,0)] else []) else []
def eqG (r : W4) (i l : T) (j : K) : List Cell :=
  if wt j ≤ 5 then
    line (wing (link r i)) (xx l) j ++ line (wing (link r l)) (xx i) j
  else []
def eqQ (r : W4) (j : K) : List Cell :=
  if wt j ≤ 5 then
    line (wing (link r 0)) (yy 0) j ++ line (wing (link r 1)) (yy 1) j ++
    line (wing (link r 2)) (yy 2) j
  else []

def eqn (c : Code) (j : K) : List Cell :=
  match c.val with
  | 0 => eqS j
  | 1 => eqT 0 j
  | 2 => eqT 1 j
  | 3 => eqT 2 j
  | v+4 =>
    let r := Fin.ofNat 15 (v/4)
    match v%4 with
    | 0 => eqG r 0 1 j
    | 1 => eqG r 0 2 j
    | 2 => eqG r 1 2 j
    | _ => eqQ r j

def live (i : N) (j : K) : Bool :=
  if i.val < 3 then decide (wt j < 3) && !(sq j)
  else if i.val = 3 then decide (wt j < 3)
  else if i.val < 25 then decide (wt j < 5)
  else j == 0

-- Per coefficient, the low eight bits select the output coordinate
-- and the following six select an equation family. The final three
-- bits give the rank in the elimination. checkAll verifies occurrence
-- exactly once and strict decrease at all other terms of that equation.
def rawSol : ℕ → ℕ
  | 0 => 0x20219012c809e40422020901240000403f201f10128807a0000201d900e8807240380000100708036401f200d1006480304007
  | 1 => 0x202d1016480be4058202b901580000405420299014880a200002023a0118808a40440000100a480504027201310094803a400c
  | 2 => 0x20339019880ca40642031901880000405e202e9017080b60000402710134809840480000100cc806440312018100a880424011
  | 3 => 0x2092108b8866841232091108ac82424120208f9089c823c411d208e1046c82344119208c1042c8214420e208490420820e4101
  | 4 => 0x4249912488b2e849122ca9123c8f28848e2246a12310916448a23c7a1224891084874243112148f1444844241912088f0a4782623f311f50afe8790623db11e988f2878b423c311dd0f0c87838239c11c98ae8c77c6238411bd8ef2c7778235c15b20ee3076fa3b52118088be4565422f1158c88b8445b422d1116508b08457222b1115488a8845322291114488a0c44b622521535089084476223211150888c43f62a0b10f5887904384217910b88a68842d2299110ac8854442942141109c884c4425421021489083c841d620c910408a26440e22069103108104402
  | 5 => 0x2240922488d2e4480223f91a508f2a888e2446a22311320488a25c7a22249110888744431221497144884444192208970a4b82223b111d488e8477f643db21e992f88b8b443c321dd170c8b832237111b488d847746438425c596f2cb772234911a08ed90b6f23b41113c90be46652227111348cc4444c442d1216510b0895d242b1215490a8885324291214490a044432221111048880884764a4a21151088443b221d110e5907844372212120b88c6844232211118c48842482944961209c904c4825220e1106c8834881d220c1102c88144612220492030880e4401
  | 6 => 0x4649932489b2e8c9126ca9323c9f288c8e2646a323119164c8a27c7915ec8d108c874643132149f14457822bb91a089f0a4784663f331f51afe8f9022b9b31e998f28f8b22b8115bd1f0c477822b7431c99ae8cf7c22b5915a99ef2477022b4915a21ee2476b23b4a318098be4d65462f1358c98b84c5b22a59196518b08c57262b131548a8e45462329131448a8845436625235351890453f229f231148a78453b229d330f48a7045372292118b89a688c2d2699130ac98544520228f9189c984c451d228e1146d183c4519228c1142c8a14460e2606914208a0e4501
  | 7 => 0x244094248952e4880243f92a50972a887e2846a21f510f8508a29c7a4224a1109087484314214a7145084484194208a70a5382243b121d490e84b7f4439a21c910e28b7c483c341dd270c93832437121b490d84b744435a21a916e2d3772434921a096d88b6a25b41213ca0be4a6524271213494c4484c44259416510948849282b14154a0a89053282914144a0a048432421121049080883f441f220f52088483b241d120e5107048372412140b8946848232411128c490425029440f9409ca04c5025240e1206c90348819240c1202c90144a12240494030900e4801
  | 8 => 0x2640952489d2e4c80263f93a509f2a948e2a46a52312b20548a2bc7925ec951094874a4315214af14497824bb92a08af0a4b84263b131d498e84f7f24b9b51e9aaf8978b24b8125bd2f0c4b7824b7131b498d84f7424b5925a9aef24b7024b4925a09ed84b6b25b49313ca8be4e652627131349cc44c4c24a59296528b0955d2a2b15154928e4946252915144928849432621131049880493f249f251149278493b249d130e4927049372492128b89c684c232611138c498424920248f9289ca84c491d248e1246c98344919248c1242c92144a0e260492420920e4901
  | 9 => 0x4c4996248b32e98912cca9623cb7288d7e2c46a62313116588a2dc7935ec9d108d7a46bc96214b7144d7826bb93a08b70a4f8446bb361f532fe9b9026b9a35c91ae29b8b26b8135bd1ef44f7826b7235b51ad8db7c26b5935a91ee44f7026b4935a11eda4f6b27b4a353cb0be59654c2f1658cb0b8585b26a5939651a948d492c2b161549a8e4d462729161449a884d4346a12350530904d3f269f234f49a784d3b269d234e49a704d372692138b8b2688d232c99160acb0544d20268f9389cb04c4d1d268e1346d1a344d19268c1342c9a144e0e2c06934209a0e4d01
  | 10 => 0x284097248a52e5080283f94a50a72a907e2e46a41f520f85c8a2fc7a7224b9109c874e4317214bf145c844e4197208bf0a5f82283b141d4a0e8537f4839a41c920e2937c4e3c341bd3f0c9f832837141b4a0d853744835a41a926e2d36f2834941a0a6d8936a29b41413cb8be5265282714134a4c4504c482597165209490492e2b17154b8a89c532e2917144b8a05043282114104a080903f481f240f53888503b281d140e5207050372812170b8a46850232811148c4a0425c29480f9709cb84c5c25280e1406ca0349019280c1402ca0145212280497030a00e5001
  | 11 => 0x2a4098248ad2e54802a3f95a50af2a947e3046a51f528f8608a31c7945eca510a087504318214c714517828bb94a08c70a53842a3b151d4a8e8577f28b9a51c928e2977c28b8145bd470c537828b7151b4a8d8577428b5945a92ee2537028b4945a0aed8536b29b49513cc0be56652a2715134acc4544c28a59496528949449302b18154a28e5146292918144a28851432a2115104a880513f289f250f4a278513b289d150e4a27051372892148b8ac6854232a11158c4a8425120288f9489cc04c511d288e1446ca8345119288c1442ca214520e2a0494420a20e5101
  | 12 => 0x2c4099248b52e58802c3f96a50b72a957e3246a92314b20648a33c7955ecad10957a4abc99214cf1455782abb95a08cf0a57842c3b161d4b0e85b7f2ab9a55c92ae2a78b2ab8155bd2ef457782ab7161b4b0d85b742ab5955a92ee457702ab4955a0b6d8576b2bb49613cc8be5a652c2716134b4c4584c2aa5959652a949549322b19154aa8e55462b2919144aa8855432c2116104b080553f2a9f254f4aa78553b2a9d160e4aa7055372a92158b8b46858232c11168c4b04255202a8f9589cc84c551d2a8e1546cb03455192a8c1542caa14560e2c0495420aa0e5501
  | 13 => 0x54499a248d32ea89134ca9a23cd728997e3446aa2315116688a35c7965ecb510997a4cbc9a214d71459782cbb96a08d70a5b844cbb365d552feab902cb9a65c932e2ab8b2cb8165bd36f45b782cb7265b532d8db752cb5965a936e45b702cb4965a136da5b6b2db4a653cd0be6965542f1a58cd0b8685b2ca59696532949949342b1a154b28e59462d291a144b28859434ca1265055090593f2c9f264f4b278593b2c9d264e4b27059372c92168b8d268992334991a0acd05459202c8f9689cd04c591d2c8e1646d323459192c8c1642cb2145a0e340696420b20e5901
  | 14 => 0x2e409b248bd2e5c802e3f97a50bf2a9c7e3646a71f538f86c8a37c7b71ecd910dc7a6e3c9b214df146c848e3b9b208df0a6f822e3b171d4b8e85f7f4e39a71c938e29f7c6e38371bdbef31f772e37171b4b8d85f744e35a71a93ee2df6f2e34971a0bed89f6a2fb41713cd8be5e652e2717134bcc45c4c4e259b16538949c49362b1b154d8a8dc4636291b144d8a05c432e2117104b8809c3f4e1f270f5b8785c3b2e1d170e538705c372e121b0b8bc685c232e11178c4b8426c294e0f9b09cd84c6c252e0e1706cb8349c192e0c1702cb8145e122e049b030b80e5c01
  | 15 => 0x30409c248c52e6080303f98a50c72aa07e3846a81f540f8708a39c7975ecbd10b087703c9c214e7145d782ebb97a08e70a5f84303b181d4c0e8637f2eb9a81c940e2a37c2eb8175bdc6f25f782eb7181b4c0d863742eb5975a946e25f702eb4975a0c6d85f6b2fb49813ce0be6265302718134c4c4604c2ea5979654094a049382b1c154ba8e5d462f291c144ba885d43302118104c0805d3f2e9f280f4ba785d3b2e9d180e4ba705d372e92178b8c46860233011188c4c0425d202e8f9789ce04c5d1d2e8e1746cc0345d192e8c1742cba145e0e300497420ba0e5d01
  | 16 => 0x32409d248cd2e6480323f99a50cf2aa17e3a46a91f548f8748a3bc7985ecc510a17a50bc9d214ef14617830bb98a08ef0a6384323b191d4c8e8677f30b9a85c942e2a77c30b8185bd46f4637830b7191b4c8d8677430b5985a946e4637030b4985a0ced8636b31b49913ce8be6665322719134ccc4644c30a5989654294a1493a2b1d154c28e614631291d144c2886143322119104c880613f309f284f4c278613b309d190e4c27061373092188b8cc6864233211198c4c8426120308f9889ce84c611d308e1846cc8346119308c1842cc214620e320498420c20e6101
  | 17 => 0x34409e248d52e6880343f9aa50d72aa57e3c46b95f57320788a3dc7995eccd10a57a52bc9e214f714657832bb99a08f70a6784343b1a1d4d0e86b7f32b9a95c94ae2e77d32b8195bd4ef4677832b71a1b4d0d86b7432b5995a94ee4677032b4995a0d6d8676b33b49a13cf0be6a6534271a134d4c4684c32a5999654a94a5493c2b1e154ca8e654633291e144ca88654334211a104d080653f329f294f4ca78653b329d1a0e4ca7065373292198b8d468682334111a8c4d0426520328f9989cf04c651d328e1946cd0346519328c1942cca14660e340499420ca0e6501
  | 18 => 0x74c09f248fb2f29803eca9f23cff28a97e3e46ba5f5d2f87c8a3fc79a5ecd510a97a54bc9f214ff14697834bb9aa08ff0a6b8454bb3a5d5d2e92b8034b9aa5c952e2eb7d34b81a5bd56f46b7834b72a5b552d8eb7534b59a5a956e46b7034b49a5a156da6b6b35b4aa53cf8be7d6574a71f58cf8b87c5b34a59a9655294a9493e2b1f154d28e694635291f144d288694354a12a505d280693f349f2a4f4d278693b349d2a4e4d270693734921a8b8fa68a9233e991f0acf8546920348f9a89cf84c691d348e1a46d52346919348c1a42cd2146a0e3e069a420d20e6901
  | 19 => 0x3640ab24cdd2e6c80363f9ba50df2aac7e76472b1f558f8ac9157c83b1ee5912ec7a763cbb231df172c78963bcb21e5f0d6f83363b1b1d4d8e86f7f5639ab1c958e2af7c76383b1bddef32f7736371b1b4d8d86f745635ab1a95ee2ef6f36349b1a0ded8af6a37b41b13d58c06e6536271b134dcc46c4c5625bb1695894ac49562f2b121d88eec46762c3b11658886c4336211b104d880ac3f561f2b0f5d8786c3b361d1b0e558706c3736122b0bcdc686c2336111b8c4d842ac20560fab0b5583cec1d360e1b06cd834ac19360c1b02cd8146e123604ab020d80e6c01
  | 20 => 0x3840ac24ce52e7080383f9ca50e72ab07e78472c1f560f8b09159c81b5ecdd10f07a783cbc231e7166d7836bb9ba0a670c6f84383b1c1d4e0e8737f36b9ac1c960e2b37c36b81b5bde6f26f7836b71c1b4e0d8737436b59b5a966e26f7036b49b5a0e6d86f6b37b49c13d60c0726538271c134e4c4704c36a59b9656094b049582f2c120da8e6d4637293c114da886d4338211c104e0806d3f369f2c0f4da786d3b369d1c0e4da706d3736921b8b8e468702338111c8c4e0426d20368f9b89d603c6d1d368e1b46ce0346d19368c1b42cda146e0e38049b420da0e6d01
  | 21 => 0x3a40ad24ced2e74803a3f9da50ef2ab17e58c72d1f568f8b4915bc81c5ece510b17a58bcac619ef16717838bb9ca09670e73843a3b1d1d4e8e8777f38b9ac5c962e2b77c38b81c5bd66f4737838b71d1b4e8d8777438b59c5a966e4737038b49c5a0eed8736b39b49d13d62c076653a271d134ecc4744c38a59c9656294b14958abad120e28e714639292c514e28871433a211d104e880713f389f2c4f4e278713b389d1d0e4e270713738921c8b8ec6874233a111d8c4e8427120388f9c89d623c711d388e1c46ce8347119388c1c42ce214720e3a049c420e20e7101
  | 22 => 0x3c40ae24cf52e78803c3f9ea50f72ab57e5ac72e1f570f8b8915dc81d5eced10b57a5abcad619ef1875783abb9da096f0e77843c3b1e1d4f0e87b7f3ab9ad5c96ae2bb7c3ab81d5bd6ef477783ab71e1b4f0d87b743ab59d5a96ee477703ab49d5a0f6d8776b3bb49e13d6ac07a653c271e134f4c4784c3aa59d9656a94b5495aabae120ea8e75463b292d514ea8875433c211e104f080753f3a9f2d4f4ea78753b3a9d1e0e4ea7075373a921d8b8f46878233c111e8c4f04275203a8f9d89d6a3c751d3a8e1d46cf03475193a8c1d42cea14760e3c049d420ea0e7501
  | 23 => 0x3e40be64cfd2e7c803e3f9fa50ff2ab97e5cc73e5f5f2f8f98b9dc89e5ecf510b97a5cbcae619f71879783cbb9ea09770e7b843e3b1f1d4f8e87f7f3cb9ae5c972e2fb7d3cb81e5bd76f47b783cb71f1b4f8d87f743cb59e5a976e47b703cb49e5a0fed87b6b3db49f13d72c07e653e271f134fcc47c4c3ca59e9657294b9495cabbe520f28e79463d292e514f28879433e211f104f880793f3c9f2e4f4f278793b3c9d1f0e4f27079373c921e8b8fc687c233e111f8c4f84279203c8f9e89d723c791d3c8e1e46cf83479193c8c1e42cf2147a0e3e049e420f20e7901
  | 24 => 0x7ec0bf64e7b333d809ebfcf642ff2cbd7e5ec73f5f5faf8fd8b9fc89f5ecfd10bd7a5ebcaf619ff187d783ebb9fa097f0e7f845ebb3f5d5fae93f803eb9af5c97ae2ff7d3eb81f5bd7ef47f783eb72f5b57ad8ff753eb59f5a97ee47f703eb49f5a17eda7f6b3fb4af53d7ac0fd677ea73f535fabb3d4c3ea59f9657a94bd495eabbf520fa8e7d463f292f514fa887d435ea12f505fa807d3f3e9f2f4f4fa787d3b3e9d2f4e4fa707d373e921f8b97a6cbd235e912f4b1fa427d203e8f9f89d7a3c7d1d3e8e1f46d7a347d193e8c1f42cfa147e0e5e849f420fa0e7d01
  | 25 => 0x4060
  | 26 => 0x4315
  | _ => 0

def dataSol (p : Cell) := (rawSol p.1.val >>> (17*p.2.val)) % 131072
def level (p : Cell) := dataSol p / 16384
def useRow (p : Cell) :=
  eqn (Fin.ofNat 64 (dataSol p / 256)) (Fin.ofNat 175 (dataSol p % 256))

def before (p q : Cell) : Bool := live q.1 q.2 && decide (level q < level p)

def checkRow (i : N) (j : K) : Bool :=
  let p := (i,j)
  !live i j || ((useRow p).count p == 1 && (useRow p).all fun q => q == p || before p q)

set_option maxHeartbeats 6000000 in
lemma checkAll : allF (fun i : N => allF (checkRow i)) = true := by decide +kernel

lemma rows_unique {R : Type} [AddCommMonoid R] (V : Cell → R)
    (hs : ∀ j, ((eqS j).map V).sum = 0)
    (ht : ∀ i j, ((eqT i j).map V).sum = 0)
    (hg : ∀ r i l j, ((eqG r i l j).map V).sum = 0)
    (hq : ∀ r j, ((eqQ r j).map V).sum = 0)
    (p : Cell) (h : live p.1 p.2 = true) : V p = 0 := by
  have he (c : Code) (j : K) : ((eqn c j).map V).sum = 0 := by
    unfold eqn
    split
    · exact hs _
    · exact ht _ _
    · exact ht _ _
    · exact ht _ _
    · dsimp only
      split
      · exact hg _ _ _ _
      · exact hg _ _ _ _
      · exact hg _ _ _ _
      · exact hq _ _
  induction p using WellFounded.induction (measure level).wf with
  | h p ih =>
    have hc : checkRow p.1 p.2 = true := fromF (fromF checkAll p.1) p.2
    simp only [checkRow, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, Bool.or_eq_true, before, decide_eq_true_eq] at hc
    have hu : ((useRow p).map V).sum = 0 := he _ _
    have sub (q : Cell) (hq' : q ∈ useRow p) : V q = if q = p then V p else 0 := by
      split
      · exact congrArg V ‹q = p›
      · obtain ⟨a,b⟩ := (hc.2 q hq').resolve_left ‹q ≠ p›
        exact ih q b a
    have hsum (l : List Cell) (a : ∀ q ∈ l, V q = if q = p then V p else 0) :
        (l.map V).sum = l.count p • V p := by
      induction l with
      | nil => simp
      | cons q l hl =>
        rw [List.map_cons, List.sum_cons, a q List.mem_cons_self,
          hl (fun z hz => a z (List.mem_cons_of_mem _ hz)), List.count_cons]
        by_cases e : q = p
        · simp [e, add_smul, add_comm]
        · simp [e]
    rw [hsum _ sub, hc.1, one_smul] at hu
    exact hu

end SixVariables

namespace SixVariables

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F}

def van (f : Frame h B) (I : Ideal A) (x : B) : Prop := ∀ j, f.u x j ∈ I

def high (f : Frame h B) (I : Ideal A) (n : ℕ) (x : B) : Prop :=
  ∀ j, wt j < n → f.u x j ∈ I

def filt (f : Frame h B) (I : Ideal A) : Prop :=
  ∀ (g : G) (j : K), high f I (wt j + 1) (f.z g * bas f j)

def cx (f : Frame h B) (I : Ideal A) (x : B) (j : K) :=
  Ideal.Quotient.mk I (f.u x j)

variable {f : Frame h B} {I J : Ideal A} {x y : B} {m n : ℕ}

lemma high_iff : high f I n x ↔ ∀ j, wt j < n → cx f I x j = 0 := by
  simp only [high, cx, Ideal.Quotient.eq_zero_iff_mem]

lemma van_iff : van f I x ↔ ∀ j, cx f I x j = 0 := by
  simp only [van, cx, Ideal.Quotient.eq_zero_iff_mem]

lemma cx_add (f : Frame h B) (I : Ideal A) (x y : B) (j : K) :
    cx f I (x+y) j = cx f I x j + cx f I y j := by simp [cx]

lemma cx_sub (f : Frame h B) (I : Ideal A) (x y : B) (j : K) :
    cx f I (x-y) j = cx f I x j - cx f I y j := by simp [cx]

lemma cx_scale (f : Frame h B) (I : Ideal A) (a : A) (x : B) (j : K) :
    cx f I (a • x) j = Ideal.Quotient.mk I a * cx f I x j := by
  simp [cx]

lemma cx_sum {ι : Type} (f : Frame h B) (I : Ideal A) (t : Finset ι) (x : ι → B) (j : K) :
    cx f I (∑ i ∈ t, x i) j = ∑ i ∈ t, cx f I (x i) j := by
  simp [cx, map_sum, Finset.sum_apply]

lemma cx_bas (f : Frame h B) (I : Ideal A) (i j : K) :
    cx f I (bas f i) j = if i = j then 1 else 0 := by
  simp [cx, bas_at, apply_ite (Ideal.Quotient.mk I)]

lemma van.high (hx : van f I x) (n : ℕ) : high f I n x := fun j _ => hx j
lemma high.down (hx : high f I n x) (le : m ≤ n) : high f I m x :=
  fun j p => hx j (p.trans_le le)

lemma high.weaken (hx : high f I n x) (le : I ≤ J) : high f J n x :=
  fun j p => le (hx j p)

lemma high.add (hx : high f I n x) (hy : high f I n y) : high f I n (x+y) := by
  intro j hj
  rw [map_add, Pi.add_apply]
  exact I.add_mem (hx j hj) (hy j hj)

lemma high.sub (hx : high f I n x) (hy : high f I n y) : high f I n (x-y) := by
  intro j hj
  rw [map_sub, Pi.sub_apply]
  exact I.sub_mem (hx j hj) (hy j hj)

lemma high.scale (hx : high f I n x) (a : A) : high f I n (a • x) := by
  intro j hj
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_left _ (hx j hj)

lemma high.sum {ι : Type} {t : Finset ι} {v : ι → B}
    (hv : ∀ i ∈ t, high f I n (v i)) : high f I n (∑ i ∈ t, v i) := by
  intro j hj
  rw [map_sum, Finset.sum_apply]
  exact I.sum_mem fun i hi => hv i hi j hj

lemma high_bas (f : Frame h B) (I : Ideal A) (j : K) : high f I (wt j) (bas f j) := by
  intro i hi
  rw [bas_at, if_neg (show j ≠ i by rintro rfl; omega)]
  exact I.zero_mem

lemma high_zero (f : Frame h B) (I : Ideal A) (n : ℕ) : high f I n 0 :=
  fun _ _ => by simp

lemma high_nil (f : Frame h B) (I : Ideal A) (x : B) : high f I 0 x :=
  fun _ hj => False.elim (Nat.not_lt_zero _ hj)

lemma van.scalar {a : A} (ha : a ∈ I) (x : B) : van f I (a • x) := by
  intro j
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ ha

lemma mul_split (f : Frame h B) (x y : B) :
    ∑ j, f.u x j • (y * bas f j) = y * x := by
  simp only [← mul_smul_comm, ← Finset.mul_sum, split_sum]

lemma van.mul (hx : van f I x) (y : B) : van f I (y * x) := by
  intro j
  rw [← mul_split f x, map_sum, Finset.sum_apply]
  exact I.sum_mem fun i _ => van.scalar (f := f) (hx i) _ j

lemma van.transfer (hx : van f I x) (g : Frame h B) : van g I x := by
  intro j
  rw [← split_sum f x, map_sum, Finset.sum_apply]
  exact I.sum_mem fun i _ => van.scalar (f := g) (hx i) _ j

lemma van.sub (hx : van f I x) (hy : van f I y) : van f I (x-y) := by
  intro j
  rw [map_sub, Pi.sub_apply]
  exact I.sub_mem (hx j) (hy j)

lemma van.add (hx : van f I x) (hy : van f I y) : van f I (x+y) := by
  intro j
  rw [map_add, Pi.add_apply]
  exact I.add_mem (hx j) (hy j)

lemma filt.mul_g (H : filt f I) (g : G) (hx : high f I n x) :
    high f I (n+1) (f.z g * x) := by
  rw [← mul_split f x]
  apply high.sum
  intro i _
  by_cases hi : wt i < n
  · exact (van.scalar (hx i hi) _).high _
  · exact ((H g i).down (by omega)).scale _

lemma filt.word (H : filt f I) (w : Word) (hx : high f I n x) :
    high f I (n+w.length) (wordVal f.z w * x) := by
  induction w with
  | nil => simpa [wordVal] using hx
  | cons g w ih =>
    rw [word_cons, mul_assoc, List.length_cons, ← Nat.add_assoc]
    exact H.mul_g _ ih

lemma filt.monom (H : filt f I) (w : Word) :
    high f I w.length (wordVal f.z w) := by
  simpa using H.word w (high_nil f I 1)

lemma filt.mul (H : filt f I) (hx : high f I n x) (hy : high f I m y) :
    high f I (n+m) (x*y) := by
  rw [mul_comm, ← mul_split f x]
  apply high.sum
  intro i _
  by_cases hi : wt i < n
  · exact (van.scalar (hx i hi) _).high _
  · rw [mul_comm y]
    exact ((H.word (rep i) hy).down (by unfold wt at hi; omega)).scale _

lemma filt_start (f : Frame h B) : filt f (RingHom.ker h) := by
  intro g j k hk
  have E := red_gmul f.toSeed g (gen_red f g) (bas f j)
  rw [red_single f.u (bas f j) j (f.exactBasis _)] at E
  change red h f.u _ k = 0
  rw [E, op_at, ← List.sum_toFinset _ (adj_ok g k).2.1]
  apply Finset.sum_eq_zero
  intro i hi
  have hd := row_deg (List.mem_toFinset.mp hi)
  exact if_neg (show j ≠ i by rintro rfl; omega)

end
end SixVariables

namespace SixVariables

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F}

abbrev nxt (h : A →+* F) (I : Ideal A) := I * RingHom.ker h

def pure2 (i : T) : K := if i.val = 0 then 7 else if i.val = 1 then 12 else 17

lemma pure2_ok (i : T) : rep (pure2 i) = [xx i, xx i] := by
  have t : allF (fun k : T => rep (pure2 k) == [xx k,xx k]) = true := by decide +kernel
  exact beq_iff_eq.mp (fromF t i)

def xs (f : Frame h B) (i : T) : B := f.z (xx i)
def ys (f : Frame h B) (i : T) : B := f.z (yy i)
def quad (f : Frame h B) :=
  xs f 0 * ys f 0 + xs f 1 * ys f 1 + xs f 2 * ys f 2
def tri (f : Frame h B) := ys f 0 * ys f 1 * ys f 2
def pent (f : Frame h B) (r : W5) := wordVal f.z (pw5 r)

def evenFree (f : Frame h B) (x : B) :=
  x - ∑ i : T, f.u x (pure2 i) • bas f (pure2 i)

def remS (f : Frame h B) (i : T) := evenFree f (ys f i ^ 2)

structure Stage (f : Frame h B) (I : Ideal A) : Prop where
  ok : filt f I
  two : (2 : A) ∈ I
  le : I ≤ RingHom.ker h
  squares : ∀ i, high f I 3 (remS f i)

variable {f : Frame h B} {I : Ideal A} {x y : B} {n : ℕ}

lemma pure2_basis (f : Frame h B) (i : T) : bas f (pure2 i) = xs f i ^ 2 := by
  simp [bas, pure2_ok, wordVal, xs, pow_two]

lemma evenFree_at (f : Frame h B) (x : B) (j : K) :
    f.u (evenFree f x) j = if sq j then 0 else f.u x j := by
  have ids : ∀ k : K, sq k = true ↔ pure2 0 = k ∨ pure2 1 = k ∨ pure2 2 = k := by
    intro k
    have e : pure2 0 = 7 ∧ pure2 1 = 12 ∧ pure2 2 = 17 := by decide
    rw [e.1, e.2.1, e.2.2]
    simp only [sq, Bool.or_eq_true, beq_iff_eq, or_assoc]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  rw [evenFree, map_sub, Pi.sub_apply, map_sum, Finset.sum_apply]
  simp only [Fin.sum_univ_three, map_smul, Pi.smul_apply, smul_eq_mul, bas_at]
  have dp : pure2 0 ≠ pure2 1 ∧ pure2 0 ≠ pure2 2 ∧ pure2 1 ≠ pure2 2 := by decide
  by_cases hh : sq j = true
  · rw [if_pos hh]
    rcases (ids j).mp hh with rfl|rfl|rfl <;>
      simp [dp.1, dp.2.1, dp.2.2, Ne.symm dp.1, Ne.symm dp.2.1, Ne.symm dp.2.2]
  · rw [if_neg hh]
    have ne := mt (ids j).mpr hh
    simp only [not_or] at ne
    simp [ne.1, ne.2.1, ne.2.2]

lemma high.evenFree (hx : high f I n x) : high f I n (evenFree f x) := by
  intro j hj
  rw [evenFree_at]
  split
  · exact I.zero_mem
  · exact hx j hj

lemma van.evenFree (hx : van f I x) : van f I (evenFree f x) :=
  fun j => (hx.high (wt j + 1)).evenFree j (Nat.lt_succ_self _)

lemma van.zero (f : Frame h B) (I : Ideal A) : van f I 0 := by intro i; simp

lemma lift_scalar {a b c : A} (ha : a ∈ I) (he : h b = h c) :
    Ideal.Quotient.mk (nxt h I) a * Ideal.Quotient.mk (nxt h I) b =
      Ideal.Quotient.mk (nxt h I) a * Ideal.Quotient.mk (nxt h I) c := by
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
  exact Ideal.mul_mem_mul ha (show b-c ∈ RingHom.ker h by rw [RingHom.mem_ker, map_sub, he, sub_self])

lemma high.raise {b : A} (hx : high f I n x) (hb : b ∈ RingHom.ker h) :
    high f (nxt h I) n (b • x) := by
  intro j hj
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact Ideal.mul_mem_mul (hx j hj) hb

lemma high.raise' {b : A} (hx : high f (RingHom.ker h) n x) (hb : b ∈ I) :
    high f (nxt h I) n (b • x) := by
  intro j hj
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_mul hb (hx j hj)

lemma act_res (f : Frame h B) (g : G) (j k : K) :
    h (f.u (f.z g * bas f j) k) = h (if j ∈ row g k then 1 else 0) := by
  have E := red_gmul f.toSeed g (gen_red f g) (bas f j)
  rw [red_single f.u (bas f j) j (f.exactBasis _)] at E
  change red h f.u _ k = _
  rw [E, op_at, ← List.sum_toFinset _ (adj_ok g k).2.1]
  unfold e unitVec
  simp [apply_ite h]

lemma filtered_act (H : filt f I) (g : G) (hx : high f I n x)
    (hx0 : van f (RingHom.ker h) x) (k : K) (hk : wt k < n+1) :
    cx f (nxt h I) (f.z g * x) k = ((row g k).map (cx f (nxt h I) x)).sum := by
  rw [← mul_split f x, cx_sum, ← List.sum_toFinset _ (adj_ok g k).2.1]
  have hr : (row g k).toFinset = Finset.univ.filter (fun j => j ∈ row g k) := by
    ext; simp
  rw [hr, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : wt i < n
  · rw [cx_scale]
    unfold cx
    rw [lift_scalar (hx i hi) (act_res f g i k)]
    split <;> simp
  · have z := (H g i).raise (hx0 i)
    have he := high_iff.mp z k (by omega)
    rw [he, if_neg (show i ∉ row g k by intro a; have := row_deg a; omega)]

lemma filtered_up (H : filt f I) (g : G) (hx : high f (nxt h I) n x)
    (hx0 : van f (RingHom.ker h) x) : high f (nxt h I) (n+1) (f.z g * x) := by
  rw [high_iff]
  intro k hk
  rw [filtered_act H g (hx.weaken Ideal.mul_le_left) hx0 k hk,
    ← List.sum_toFinset _ (adj_ok g k).2.1]
  apply Finset.sum_eq_zero
  intro j hj
  have := row_deg (List.mem_toFinset.mp hj)
  exact high_iff.mp hx j (by omega)

lemma filtered_word_up (H : filt f I) (w : Word) (hx : high f (nxt h I) n x)
    (hx0 : van f (RingHom.ker h) x) :
    high f (nxt h I) (n+w.length) (wordVal f.z w * x) := by
  induction w with
  | nil => simpa [wordVal] using hx
  | cons g w ih =>
    rw [word_cons, mul_assoc, List.length_cons, ← Nat.add_assoc]
    exact filtered_up H g ih (hx0.mul _)

end
end SixVariables

namespace SixVariables

def other (i : T) : Word :=
  if i.val = 0 then [yy 1,yy 2] else if i.val = 1 then [yy 0,yy 2] else [yy 0,yy 1]

lemma other_ok (i : T) : rep (opp i) = other i := by
  have t : allF (fun k : T => rep (opp k) == other k) = true := by decide +kernel
  exact beq_iff_eq.mp (fromF t i)

lemma pw4_len (v : W4) : (pw4 v).length = 4 := by
  have t : allF (fun w : W4 => (pw4 w).length == 4) = true := by decide +kernel
  exact beq_iff_eq.mp (fromF t v)

lemma pw5_len (v : W5) : (pw5 v).length = 5 := by
  have t : allF (fun w : W5 => (pw5 w).length == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (fromF t v)

lemma deg_one (j : K) (hj : wt j = 1) : ∃ g, j = gen g := by
  have t : allF (fun k : K => !(wt k == 1) || gen (Fin.ofNat 6 (k.val - 1)) == k) = true := by
    decide +kernel
  have b := fromF t j
  simp only [hj, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at b
  exact ⟨_, b.symm⟩

lemma deg_zero (j : K) (hj : wt j = 0) : j = 0 := by
  have t : allF (fun k : K => !(wt k == 0) || k == 0) = true := by decide +kernel
  have b := fromF t j
  simpa only [hj, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] using b

lemma deg_gen (g : G) : wt (gen g) = 1 := by rw [wt, rep_gen]; rfl

lemma pure2_wt (i : T) : wt (pure2 i) = 2 := by rw [wt, pure2_ok]; rfl

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F}

def pairProd (f : Frame h B) (i j : T) := (xs f i * ys f i) * (xs f j * ys f j)
def crossP (f : Frame h B) := pairProd f 0 1 + pairProd f 0 2 + pairProd f 1 2

lemma expandQuad (f : Frame h B) :
    quad f ^ 2 = xs f 0 ^ 2 * ys f 0 ^ 2 + xs f 1 ^ 2 * ys f 1 ^ 2 +
      xs f 2 ^ 2 * ys f 2 ^ 2 + (2:A) • crossP f := by
  rw [show (2:A) • crossP f = 2 * crossP f by rw [Algebra.smul_def, map_ofNat]]
  unfold quad crossP pairProd
  ring

lemma red_eval (f : Frame h B) (w : Word) :
    red h f.u (wordVal f.z w) = ((reach w).map e).sum :=
  (red_word f.toSeed _ (gen_red f) w).trans (reaches w)

lemma van_red (f : Frame h B) (x : B) : van f (RingHom.ker h) x ↔ red h f.u x = 0 := by
  simp only [van, RingHom.mem_ker, funext_iff, red, Pi.zero_apply]

lemma red_add (f : Frame h B) (x y : B) :
    red h f.u (x+y) = red h f.u x + red h f.u y := by
  funext i; simp [red]

lemma red_self (v : K → F) : v + v = 0 := by
  have u : ∀ a : F, a+a=0 := by decide
  funext i
  exact u (v i)

lemma square_van (f : Frame h B) (i : T) : van f (RingHom.ker h) (ys f i ^ 2) := by
  have t : allF (fun k : T => reach [yy k, yy k] == []) = true := by decide +kernel
  have h1 : reach [yy i, yy i] = [] := beq_iff_eq.mp (fromF t i)
  have he := red_eval f [yy i,yy i]
  rw [h1] at he
  rw [van_red]
  simpa [ys, pow_two, wordVal] using he

lemma tri_van (f : Frame h B) : van f (RingHom.ker h) (tri f) := by
  have h1 : reach [yy 0, yy 1, yy 2] = [] := by decide +kernel
  have he := red_eval f [yy 0,yy 1,yy 2]
  rw [h1] at he
  rw [van_red]
  simpa [tri, ys, wordVal, mul_assoc] using he

lemma pent_van (f : Frame h B) (i : W5) : van f (RingHom.ker h) (pent f i) := by
  have t : allF (fun k : W5 => reach (pw5 k) == []) = true := by decide +kernel
  have h1 : reach (pw5 i) = [] := beq_iff_eq.mp (fromF t i)
  rw [van_red, pent, red_eval, h1]
  rfl

lemma diag_red (f : Frame h B) (i : T) :
    red h f.u (xs f i * ys f i) = ((reach [xx i,yy i]).map e).sum := by
  simpa [xs, ys, wordVal] using red_eval f [xx i,yy i]

lemma quad_van (f : Frame h B) : van f (RingHom.ker h) (quad f) := by
  have r0 : reach [xx 0,yy 0] = [15,20] := by decide +kernel
  have r1 : reach [xx 1,yy 1] = [15] := by decide +kernel
  have r2 : reach [xx 2,yy 2] = [20] := by decide +kernel
  rw [van_red, quad, red_add, red_add, diag_red, diag_red, diag_red, r0, r1, r2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_assoc (e 15 + e 20), red_self]

lemma pair_red (f : Frame h B) (i j : T) (hij : i ≠ j) :
    red h f.u (pairProd f i j) = e 96 := by
  have v : allF (fun u : T => allF (fun t : T =>
      u == t || reach [xx u,yy u,xx t,yy t] == [96])) = true := by decide +kernel
  have r : reach [xx i,yy i,xx j,yy j] = [96] := by
    simpa [hij] using fromF (fromF v i) j
  have hv := red_eval f [xx i,yy i,xx j,yy j]
  rw [r] at hv
  simpa [wordVal, pairProd, mul_assoc, xs, ys] using hv

lemma cross_red (f : Frame h B) : red h f.u (crossP f) = e 96 := by
  rw [crossP, red_add, red_add, pair_red f 0 1 (by decide), pair_red f 0 2 (by decide),
    pair_red f 1 2 (by decide), red_self, zero_add]

lemma stage0 (f : Frame h B) : Stage f (RingHom.ker h) where
  ok := filt_start f
  two := by rw [RingHom.mem_ker, map_ofNat]; decide
  le := le_rfl
  squares i := (square_van f i).evenFree.high 3

lemma filt.quad {f : Frame h B} {I : Ideal A} (H : filt f I) :
    high f I 2 (SixVariables.quad f) := by
  have t (i : T) : high f I 2 (xs f i * ys f i) := by
    simpa [wordVal, xs, ys] using H.monom [xx i,yy i]
  exact ((t 0).add (t 1)).add (t 2)

lemma filt.tri {f : Frame h B} {I : Ideal A} (H : filt f I) :
    high f I 3 (SixVariables.tri f) := by
  simpa [wordVal, SixVariables.tri, ys, mul_assoc] using H.monom [yy 0,yy 1,yy 2]

lemma filt.pent {f : Frame h B} {I : Ideal A} (H : filt f I) (i : W5) :
    high f I 5 (SixVariables.pent f i) := by
  have k := H.monom (pw5 i)
  rw [pw5_len] at k
  exact k

end
end SixVariables

namespace SixVariables

def slot (i l : T) : K :=
  if i.val = 0 then (if l.val = 0 then 55 else if l.val = 1 then 60 else 64)
  else if i.val = 1 then (if l.val = 0 then 60 else if l.val = 1 then 80 else 85)
  else (if l.val = 0 then 64 else if l.val = 1 then 85 else 97)

lemma slot_ok : ∀ i l, even4 (slot i l) = true ∧
    (rep (slot i l) = rep (pure2 i) ++ rep (pure2 l) ∨
     rep (slot i l) = rep (pure2 l) ++ rep (pure2 i)) := by decide +kernel

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f : Frame h B} {I : Ideal A} {x y : B} {j : K}

def test4 (j : K) : Prop := wt j ≤ 4 ∧ even4 j = false

lemma paired (f : Frame h B) (i l : T) :
    bas f (pure2 i) * bas f (pure2 l) = bas f (slot i l) := by
  unfold bas
  rcases (slot_ok i l).2 with e|e
  · rw [e, word_add]
  · rw [e, word_add, mul_comm]

lemma pair_zero (f : Frame h B) (hj : test4 j) (i l : T) :
    f.u (bas f (pure2 i) * bas f (pure2 l)) j = 0 := by
  rw [paired, bas_at, if_neg]
  rintro rfl
  exact Bool.false_ne_true (hj.2.symm.trans (slot_ok _ _).1)

lemma pair_cx (f : Frame h B) (I : Ideal A) (hj : test4 j) (x : B) (i : T) :
    cx f I (xs f i ^ 2 * evenFree f x) j = cx f I (xs f i ^ 2 * x) j := by
  rw [evenFree, mul_sub, Finset.mul_sum, cx_sub, cx_sum, Finset.sum_eq_zero, sub_zero]
  intro l _
  rw [mul_smul_comm, cx_scale, ← pure2_basis]
  simp [cx, pair_zero f hj]

lemma high_sq_gen (f : Frame h B) (H : filt f I) (g : G) : high f I 2 (f.z g ^ 2) := by
  simpa [wordVal, pow_two] using H.monom [g,g]

lemma gen_rem (H : Stage f I) (g : G) : high f I 3 (evenFree f (f.z g ^ 2)) := by
  have split : ∀ u : G, (∃ i : T, u = xx i) ∨ (∃ i : T, u = yy i) := by decide
  rcases split g with ⟨i,rfl⟩|⟨i,rfl⟩
  · change high f I 3 (evenFree f (xs f i ^ 2))
    rw [← pure2_basis]
    intro k _
    rw [evenFree_at, bas_at]
    by_cases v : pure2 i = k
    · subst k
      have es : ∀ t, sq (pure2 t) = true := by decide
      rw [if_pos (es i)]; exact I.zero_mem
    · rw [if_neg v, ite_self]; exact I.zero_mem
  · exact H.squares i

lemma decomposition (f : Frame h B) (x : B) :
    x = evenFree f x + ∑ i : T, f.u x (pure2 i) • bas f (pure2 i) :=
  (sub_add_cancel _ _).symm

lemma high_even_sum (f : Frame h B) (I : Ideal A) (c : T → A) :
    high f I 2 (∑ i, c i • bas f (pure2 i)) := by
  apply high.sum
  intro i _
  exact ((high_bas f I _).down (pure2_wt i).symm.le).scale _

lemma clean_product (H : filt f I) (hj : test4 j)
    (hx : high f I 3 (evenFree f x)) (hy : high f I 3 (evenFree f y)) :
    f.u (x*y) j ∈ I := by
  let c := fun x : B => ∑ i : T, f.u x (pure2 i) • bas f (pure2 i)
  have he (z : B) : z = evenFree f z + c z := decomposition f z
  have hc (z : B) : high f I 2 (c z) := high_even_sum f I _
  have both : f.u (c x * c y) j = 0 := by
    unfold c
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum,
      Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, pair_zero f hj,
      mul_zero, Finset.sum_const_zero]
  have lt : wt j < 5 := Nat.lt_succ_of_le hj.1
  have lt' : wt j < 6 := lt.trans (by decide)
  rw [he x, he y, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, both, add_zero]
  exact I.add_mem (I.add_mem (H.mul hx hy j lt') (H.mul hx (hc y) j lt))
    (H.mul (hc x) hy j lt)

lemma clean_bas (H : Stage f I) (hj : test4 j) (i : K) (hi : 2 ≤ wt i) :
    f.u (bas f i ^ 2) j ∈ I := by
  by_cases big : 3 ≤ wt i
  · rw [pow_two]
    have w := hj.1
    exact H.ok.mul (high_bas f I i) (high_bas f I i) j (by omega)
  · have le : (rep i).length = 2 := by change wt i = 2; omega
    obtain ⟨g,l,hgl⟩ : ∃ g l, rep i = [g,l] := by
      match hk : rep i with
      | [] => simp [hk] at le
      | [_] => simp [hk] at le
      | [a,b] => exact ⟨a,b,rfl⟩
      | _::_::_::_ => simp [hk] at le
    rw [bas, hgl, word_cons]
    have ew : wordVal f.z [l] = f.z l := by simp [wordVal]
    rw [ew, mul_pow]
    exact clean_product H.ok hj (gen_rem H g) (gen_rem H l)

lemma double_van (H : Stage f I) (hx : van f (RingHom.ker h) x) :
    van f (nxt h I) ((2:A) • x) := by
  intro k
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_mul H.two (hx k)

lemma square_add (H : Stage f I) (hx : van f (RingHom.ker h) x) (y : B) (j : K) :
    cx f (nxt h I) ((x+y)^2) j =
      cx f (nxt h I) (x^2) j + cx f (nxt h I) (y^2) j := by
  have a : (x+y)^2 = x^2 + y^2 + (2:A) • (y*x) := by
    rw [Algebra.smul_def, map_ofNat]; ring
  rw [a, cx_add, cx_add, van_iff.mp (double_van H (hx.mul _)) j, add_zero]

lemma square_clean (H : Stage f I) (hj : test4 j) (hx : high f I 2 x)
    (hx0 : van f (RingHom.ker h) x) : cx f (nxt h I) (x ^ 2) j = 0 := by
  have step (i : K) : cx f (nxt h I) ((f.u x i • bas f i)^2) j = 0 := by
    rw [smul_pow, cx, Ideal.Quotient.eq_zero_iff_mem, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : wt i < 2
    · rw [pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hx i hi) (hx0 i))
    · rw [mul_comm]
      exact Ideal.mul_mem_mul (clean_bas H hj i (le_of_not_gt hi))
        (by rw [pow_two]; exact (RingHom.ker h).mul_mem_left _ (hx0 i))
  have all (s : Finset K) :
      cx f (nxt h I) ((∑ i ∈ s, f.u x i • bas f i)^2) j = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [cx]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, square_add H (van.scalar (hx0 a) _), step, ih, add_zero]
  simpa only [split_sum] using all Finset.univ

end
end SixVariables

namespace SixVariables

section
variable {R : Type} [AddCommMonoid R]
def scan (g : G) (v : K → R) (j : K) := ((row g j).map v).sum

lemma scan_zero (g : G) (j : K) : scan g (fun _ => (0:R)) j = 0 := by
  rw [scan, ← List.sum_toFinset _ (adj_ok g j).2.1]
  simp

def firstData (s : T → K → R) (a : R) (p : Cell) :=
  if h : p.1.val < 3 then s ⟨p.1.val,h⟩ p.2 else if p.1.val = 25 then a else 0

lemma first_small (s : T → K → R) (a : R) (i : T) (k : K) :
    firstData s a (small i,k) = s i k := by
  simp [firstData, small, i.isLt]

lemma first_wing (s : T → K → R) (a : R) (i : W5) (k : K) :
    firstData s a (wing i,k) = 0 := by
  have t := i.isLt
  simp [firstData, wing, show ¬ i.val + 4 < 3 by omega, show i.val + 4 ≠ 25 by omega]

lemma first_eq (s : T → K → R) (a : R) (i : T) (j : K) :
    ((linesq i j).map (firstData s a)).sum = scan (xx i) (scan (xx i) (s i)) j := by
  rw [linesq, flatSum]
  simp only [line, List.map_map, Function.comp_def, first_small, scan]
  rfl

lemma first_zero (s : T → K → R) (a : R)
    (hs : ∀ j, test4 j →
      scan (xx 0) (scan (xx 0) (s 0)) j + scan (xx 1) (scan (xx 1) (s 1)) j +
      scan (xx 2) (scan (xx 2) (s 2)) j + (if j = 96 then a else 0) = 0) :
    a = 0 ∧ ∀ i j, wt j < 3 → sq j = false → s i j = 0 := by
  let V := firstData s a
  have es (j : K) : ((eqS j).map V).sum = 0 := by
    unfold eqS V
    split
    · rename_i h
      simp only [List.map_append, List.sum_append, first_eq]
      have h96 : firstData s a (25,0) = a := rfl
      have m := hs j h
      by_cases hj : j = 96
      · simpa only [if_pos hj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h96] using m
      · simpa only [if_neg hj, List.map_nil, List.sum_nil] using m
    · rfl
  have et (i : T) (j : K) : ((eqT i j).map V).sum = 0 := by
    have e3 (k : K) : V (3,k) = 0 := rfl
    have e26 : V (26,0) = 0 := rfl
    unfold eqT
    split
    · simp only [List.map_append, List.sum_append, line, List.map_map, Function.comp_def, e3]
      split <;> simp [e26]
    · rfl
  have vw (r : W5) (g : G) (j : K) : ((line (wing r) g j).map V).sum = 0 := by
    simp [V, line, Function.comp_def, first_wing]
  have eg (r : W4) (i l : T) (j : K) : ((eqG r i l j).map V).sum = 0 := by
    unfold eqG
    split <;> simp [vw]
  have eq (r : W4) (j : K) : ((eqQ r j).map V).sum = 0 := by
    unfold eqQ
    split <;> simp [vw]
  have hu := rows_unique V es et eg eq
  refine ⟨hu (25,0) (by decide), ?_⟩
  intro i j hj hj'
  rw [← first_small s a]
  apply hu
  simp [live, small, i.isLt, hj, hj']

end

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f : Frame h B} {I : Ideal A} {j : K}

lemma sq_line (H : Stage f I) (hj : test4 j) (i : T) :
    cx f (nxt h I) (xs f i ^ 2 * ys f i ^ 2) j =
    scan (xx i) (scan (xx i) (cx f (nxt h I) (remS f i))) j := by
  rw [← pair_cx f (nxt h I) hj]
  change cx f _ (xs f i ^ 2 * remS f i) _ = _
  rw [pow_two, mul_assoc]
  have h0 : van f (RingHom.ker h) (remS f i) := (square_van _ i).evenFree
  have s := H.squares i
  have w := hj.1
  unfold xs
  rw [filtered_act H.ok (xx i) (H.ok.mul_g (xx i) s) (h0.mul _) _ (by omega)]
  unfold scan
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have := row_deg hk
  exact filtered_act H.ok (xx i) s h0 k (by omega)

lemma p_line (H : Stage f I) (j : K) :
    cx f (nxt h I) ((2:A) • crossP f) j =
      if j = 96 then Ideal.Quotient.mk (nxt h I) (2:A) else 0 := by
  have he : h (f.u (crossP f) j) = h (if j = 96 then 1 else 0) := by
    change red h f.u _ j = _
    rw [cross_red]
    simp [e, unitVec, eq_comm, apply_ite h]
  rw [cx_scale, cx, lift_scalar H.two he]
  split <;> simp

-- The coefficient of the cross terms at slot 96 detects two.
-- The other coordinates in degree at most four, apart from pure
-- products of x-squares, control the residual y-squares.
lemma kill_squares (H : Stage f I) :
    (2:A) ∈ nxt h I ∧ ∀ i, high f (nxt h I) 3 (remS f i) := by
  have he (j : K) (hj : test4 j) := square_clean H hj H.ok.quad (quad_van f)
  have hu := first_zero (fun i => cx f (nxt h I) (remS f i))
    (Ideal.Quotient.mk (nxt h I) (2:A)) (fun j hj => by
      have r := he j hj
      rw [expandQuad, cx_add, cx_add, cx_add, sq_line H hj, sq_line H hj, sq_line H hj,
        p_line H] at r
      exact r)
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp hu.1, ?_⟩
  intro i j hj
  cases b : sq j with
  | false => exact Ideal.Quotient.eq_zero_iff_mem.mp (hu.2 i j hj b)
  | true => rw [remS, evenFree_at, if_pos b]; exact Ideal.zero_mem _

end
end SixVariables

namespace SixVariables

section
variable {R : Type} [AddCommMonoid R]

def nextData (t : K → R) (a : R) (p : Cell) :=
  if p.1 = 3 then t p.2 else if p.1 = 26 then a else 0

lemma next_zero (t : K → R) (a : R)
    (ht : ∀ i j, wt j ≤ 3 →
      scan (xx i) t j + (if j = opp i then a else 0) = 0) :
    a = 0 ∧ ∀ j, wt j < 3 → t j = 0 := by
  let V := nextData t a
  have vs (i : T) (k : K) : V (small i,k) = 0 := by
    have dt : ∀ u : T, small u ≠ 3 ∧ small u ≠ 26 := by decide
    simp [V, nextData, (dt i).1, (dt i).2]
  have ez (i : T) (j : K) : ((linesq i j).map V).sum = 0 := by
    rw [linesq, flatSum]
    simp [line, Function.comp_def, vs]
  have es (j : K) : ((eqS j).map V).sum = 0 := by
    have va : V (25,0) = 0 := rfl
    unfold eqS
    split
    · simp only [List.map_append, List.sum_append, ez]
      split <;> simp [va]
    · rfl
  have et (i : T) (j : K) : ((eqT i j).map V).sum = 0 := by
    have v3 (k : K) : V (3,k) = t k := rfl
    have v26 : V (26,0) = a := rfl
    unfold eqT
    split
    · rename_i h
      simp only [List.map_append, List.sum_append, line, List.map_map,
        Function.comp_def, v3]
      have m := ht i j h
      by_cases hj : j = opp i
      · simpa only [if_pos hj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, v26, scan] using m
      · simpa only [if_neg hj, List.map_nil, List.sum_nil, scan] using m
    · rfl
  have vw (r : W5) (g : G) (j : K) : ((line (wing r) g j).map V).sum = 0 := by
    have dt : ∀ u : W5, wing u ≠ 3 ∧ wing u ≠ 26 := by decide +kernel
    simp [line, V, nextData, Function.comp_def, (dt r).1, (dt r).2]
  have eg (r : W4) (i l : T) (j : K) : ((eqG r i l j).map V).sum = 0 := by
    unfold eqG
    split <;> simp [vw]
  have eq (r : W4) (j : K) : ((eqQ r j).map V).sum = 0 := by
    unfold eqQ
    split <;> simp [vw]
  have hu := rows_unique V es et eg eq
  refine ⟨hu (26,0) (by decide), ?_⟩
  intro j hj
  exact hu (3,j) (by simp [live, hj])

end

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f : Frame h B} {I : Ideal A}

def centered (f : Frame h B) (J : Ideal A) : Prop :=
  ∀ g : G, f.u (quad f) (gen g) ∈ J

lemma sq_up (H : Stage f I) (i : T) : high f (nxt h I) 2 (ys f i ^ 2) := by
  have eq := (kill_squares H).2 i
  intro j hj
  have k : sq j = false := by
    by_contra v
    have test : ∀ r : K, sq r = true → wt r = 2 := by decide +kernel
    have := test j (Bool.eq_true_of_not_eq_false v)
    omega
  have u := eq j (by omega)
  rw [remS, evenFree_at, if_neg (by simp [k])] at u
  exact u

def minusC (f : Frame h B) := quad f - f.u (quad f) 0 • bas f 0

lemma cut_center (_H : Stage f I) (hc : centered f (nxt h I)) :
    high f (nxt h I) 2 (minusC f) ∧ van f (RingHom.ker h) (minusC f) := by
  refine ⟨?_, (quad_van f).sub (van.scalar (quad_van f 0) _)⟩
  intro j hj
  rw [minusC, map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul, bas_at]
  rcases Nat.eq_zero_or_pos (wt j) with he|he
  · rw [deg_zero j he]; simp
  · have hn : (0 : K) ≠ j := by rintro rfl; exact Nat.lt_irrefl _ he
    rw [if_neg hn, mul_zero, sub_zero]
    obtain ⟨g,rfl⟩ := deg_one j (by omega)
    exact hc g

lemma tri_reduction (f : Frame h B) (i : T) :
    ∃ r s : T, xs f i * tri f = quad f * bas f (opp i) -
      xs f r * (ys f s * ys f r ^ 2) - xs f s * (ys f r * ys f s ^ 2) := by
  rw [bas, other_ok]
  fin_cases i
  · refine ⟨1,2,?_⟩
    change xs f 0 * tri f = quad f * wordVal f.z [yy 1,yy 2] - _ - _
    simp only [quad, tri, wordVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ys]
    ring
  · refine ⟨0,2,?_⟩
    change xs f 1 * tri f = quad f * wordVal f.z [yy 0,yy 2] - _ - _
    simp only [quad, tri, wordVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ys]
    ring
  · refine ⟨0,1,?_⟩
    change xs f 2 * tri f = quad f * wordVal f.z [yy 0,yy 1] - _ - _
    simp only [quad, tri, wordVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ys]
    ring

lemma tri_est (H : Stage f I) (hc : centered f (nxt h I)) (i : T) :
    high f (nxt h I) 4 (xs f i * tri f - f.u (quad f) 0 • bas f (opp i)) := by
  have p := cut_center H hc
  have t := filtered_word_up H.ok (rep (opp i)) p.1 p.2
  have w : ∀ u : T, (rep (opp u)).length = 2 := by decide +kernel
  change high f (nxt h I) (2+(rep (opp i)).length) (bas f (opp i) * minusC f) at t
  rw [w, minusC, mul_sub, mul_comm _ (quad f), mul_smul_comm, bas_zero, mul_one] at t
  have b (r s : T) : high f (nxt h I) 4 (xs f r * (ys f s * ys f r ^ 2)) :=
    filtered_up H.ok (xx r) (filtered_up H.ok (yy s) (sq_up H r) (square_van _ _))
      ((square_van _ r).mul _)
  obtain ⟨r,s,e⟩ := tri_reduction f i
  rw [e, sub_right_comm _ _ (f.u (quad f) 0 • bas f (opp i)),
    sub_right_comm _ (xs f r * _) (f.u (quad f) 0 • bas f (opp i))]
  exact (t.sub (b r s)).sub (b s r)

-- Multiplying the quadric by the complementary pair of y's detects
-- its constant term and the low coefficients of the triple product.
lemma kill_next (H : Stage f I) (hc : centered f (nxt h I)) :
    high f (nxt h I) 2 (quad f) ∧ high f (nxt h I) 3 (tri f) := by
  have e := next_zero (cx f (nxt h I) (tri f)) (-cx f (nxt h I) (quad f) 0)
    (fun i j hj => by
      have g := high_iff.mp (tri_est H hc i) j (Nat.lt_succ_of_le hj)
      rw [cx_sub, xs, filtered_act H.ok (xx i) H.ok.tri (tri_van f) j (by omega),
        cx_scale, cx_bas] at g
      by_cases a : j = opp i
      · rw [if_pos a.symm, mul_one] at g
        rw [if_pos a]
        rw [sub_eq_add_neg] at g; exact g
      · rw [if_neg (Ne.symm a), mul_zero, sub_zero] at g
        rw [if_neg a, add_zero]
        exact g)
  refine ⟨?_, high_iff.mpr e.2⟩
  intro j hj
  by_cases a : wt j = 0
  · rw [deg_zero j a]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (neg_eq_zero.mp e.1)
  obtain ⟨g,rfl⟩ := deg_one j (by omega)
  exact hc g

end
end SixVariables

namespace SixVariables

lemma link_ok (r : W4) (i : T) : (pw5 (link r i)).Perm (xx i :: pw4 r) := by
  have t : allF (fun w : W4 => allF (fun u : T =>
      (pw5 (link w u)).isPerm (xx u :: pw4 w))) = true := by decide +kernel
  exact List.isPerm_iff.mp (fromF (fromF t r) i)

section
variable {R : Type} [AddCommMonoid R]

def lastData (v : W5 → K → R) (p : Cell) :=
  if 4 ≤ p.1.val ∧ p.1.val < 25 then v (Fin.ofNat 21 (p.1.val-4)) p.2 else 0

lemma last_wing (v : W5 → K → R) (r : W5) (g : G) (j : K) :
    ((line (wing r) g j).map (lastData v)).sum = scan g (v r) j := by
  have hlt : r.val + 4 < 25 := by omega
  simp [line, lastData, Function.comp_def, wing, scan, hlt]

lemma last_zero (v : W5 → K → R)
    (h1 : ∀ r i l j, wt j ≤ 5 →
      scan (xx l) (v (link r i)) j + scan (xx i) (v (link r l)) j = 0)
    (h2 : ∀ r j, wt j ≤ 5 →
      scan (yy 0) (v (link r 0)) j + scan (yy 1) (v (link r 1)) j +
      scan (yy 2) (v (link r 2)) j = 0) :
    ∀ r j, wt j < 5 → v r j = 0 := by
  let V := lastData v
  have vs (i : T) (k : K) : V (small i,k) = 0 := by
    simp [V, lastData, small, show ¬4 ≤ i.val by omega]
  have ez (i : T) (j : K) : ((linesq i j).map V).sum = 0 := by
    rw [linesq, flatSum]
    simp [line, Function.comp_def, vs]
  have es (j : K) : ((eqS j).map V).sum = 0 := by
    have va : V (25,0) = 0 := rfl
    unfold eqS
    split
    · simp only [List.map_append, List.sum_append, ez]
      split <;> simp [va]
    · rfl
  have et (i : T) (j : K) : ((eqT i j).map V).sum = 0 := by
    have e3 (k : K) : V (3,k) = 0 := rfl
    have e26 : V (26,0) = 0 := rfl
    unfold eqT
    split
    · simp only [List.map_append, List.sum_append, line, List.map_map, Function.comp_def, e3]
      split <;> simp [e26]
    · rfl
  have eg (r : W4) (i l : T) (j : K) : ((eqG r i l j).map V).sum = 0 := by
    unfold eqG
    split
    · simp only [V, List.map_append, List.sum_append, last_wing]
      exact h1 _ _ _ _ (by assumption)
    · rfl
  have eq (r : W4) (j : K) : ((eqQ r j).map V).sum = 0 := by
    unfold eqQ
    split
    · simp only [V, List.map_append, List.sum_append, last_wing]
      exact h2 _ _ (by assumption)
    · rfl
  have hu := rows_unique V es et eg eq
  intro r j hj
  have t := hu (wing r,j) (by
    simp [live, wing, show ¬r.val+4 < 3 by omega, show r.val+4 ≠ 3 by omega,
      show r.val + 4 < 25 by omega, hj])
  have e : Fin.ofNat 21 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  simpa [V, lastData, wing, show r.val + 4 < 25 by omega, e] using t
end

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f : Frame h B} {I : Ideal A}

lemma word_perm (z : G → B) {v w : Word} (p : v.Perm w) : wordVal z v = wordVal z w :=
  (p.map z).prod_eq

lemma link_prod (f : Frame h B) (r : W4) (i : T) :
    pent f (link r i) = xs f i * wordVal f.z (pw4 r) := by
  rw [pent, word_perm _ (link_ok r i), word_cons, xs]

-- A quintic times one further x can be formed in different orders.
-- The other constraints come from the quadric times a pure quartic.
lemma pent_step (H : Stage f I) (hc : centered f (nxt h I)) (r : W5) :
    high f (nxt h I) 5 (pent f r) := by
  have h2 : (2 : A ⧸ nxt h I) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (nxt h I)) 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (kill_squares H).1
  let v (k : W5) := cx f (nxt h I) (pent f k)
  have he (k : W5) (g : G) (j : K) (hj : wt j ≤ 5) :
      scan g (v k) j = cx f (nxt h I) (f.z g * pent f k) j :=
    (filtered_act H.ok g (H.ok.pent _) (pent_van f k) j (Nat.lt_succ_of_le hj)).symm
  have h1 (w : W4) (i l : T) (j : K) (hj : wt j ≤ 5) :
      scan (xx l) (v (link w i)) j + scan (xx i) (v (link w l)) j = 0 := by
    rw [he _ _ j hj, he _ _ j hj, link_prod, link_prod, xs, xs,
      mul_left_comm (f.z (xx l)), ← two_mul, h2, zero_mul]
  have h3 (w : W4) (j : K) (hj : wt j ≤ 5) :
      scan (yy 0) (v (link w 0)) j + scan (yy 1) (v (link w 1)) j +
      scan (yy 2) (v (link w 2)) j = 0 := by
    have g := filtered_word_up H.ok (pw4 w) (kill_next H hc).1 (quad_van f)
    rw [pw4_len] at g
    rw [he _ _ j hj, he _ _ j hj, he _ _ j hj, ← cx_add, ← cx_add,
      link_prod, link_prod, link_prod]
    have eq : f.z (yy 0) * (xs f 0 * wordVal f.z (pw4 w)) +
        f.z (yy 1) * (xs f 1 * wordVal f.z (pw4 w)) +
        f.z (yy 2) * (xs f 2 * wordVal f.z (pw4 w)) =
        wordVal f.z (pw4 w) * quad f := by unfold quad ys; ring
    rw [eq]
    exact high_iff.mp g j (Nat.lt_succ_of_le hj)
  exact high_iff.mpr (last_zero v h1 h3 r)

end
end SixVariables

namespace SixVariables

/-! Products of a generator with a basis element.  Each route is either
a direct monomial witness or a use of the quadric followed by two direct
witnesses.  The integer stores the type of the route, the residual monomial
and its two witnesses. -/

def y3 : Word := [yy 0, yy 1, yy 2]
def yi2 (i : T) : Word := [yy i, yy i]
def term (u : Word) (i : T) := u ++ [xx i, yy i]

def direct (w : Word) (v : ℕ) : Bool :=
  let n := v % 256
  let u := takeW 5 (v / 256)
  if n < 175 then w.isPerm (rep (Fin.ofNat 175 n))
  else if n < 196 then w.isPerm (u ++ pw5 (Fin.ofNat 21 (n-175)))
  else if n < 199 then w.isPerm (u ++ yi2 (Fin.ofNat 3 (n-196)))
  else w.isPerm (u ++ y3)

def routeData : ℕ → ℕ
  | 0 => 0x35bd000000000000697a000000000000b2f4000000000001ade00000000000034bc0000000000006b76000000000000d2ec000000000001add00000000000034ba0000000000006b72000000000000d2e4000000000001adc00000000000035b70000000000006b6c000000000000d6d4000000000001ada00000000000035b30000000000006b64000000000000d6c4000000000001ad800000000000035af000000000000014606dbc6000156336d00015c1b6b1456da0000000000006bd0000000000000b7a00000000000012f400000000000005101b6b18000548cda4000000000000d7800000000000016f000000000000025e00000000000000a10369630000a719a48000000000001aec0000000000002dd80000000000004bb00000000000001400692c600014a324900000000000035d00000000000005ba00000000000009740000000000001ae40000000000002dc80000000000004b9000000000000013e0000000000001ae00000000000002dc000000000000009e0000000000000d6e00000000000016dc00000000000004e80000000000006b60000000000000b6c0000000000001ad40000000000002da800000000000009c0000000000000d6800000000000016d000000000000004d80000000000006b30000000000000b660000000000001ac80000000000002d9000000000000009a0000000000000d6200000000000016c400000000000035800000000000005b00000000000000d5e00000000000016bc0000000000000408036f1800049819b40004c80dac502b6800000000000020000000000000003f80002580004800db400000000000017a00000000000001f801b58c0002380cd200000000000007d00000000000000f8000091000116036900000000000005e000000000000007b006963000089032480000000000001e800000000000003c80002300004300d2400000000000017600000000000001e000000000000003b800021c000418092400000000000017400000000000002e400000000000003b000000000000007500000000000000e800000000000002e0000000000000039800000000000007200000000000000e200000000000002dc000000000000038000000000000006f000000000000016c00000000000002d4000000000000037000000000000006d00000000000000d800000000000002d0000000000000035800000000000006a000000000000016600000000000002c80000000000000348000000000000068000000000000016200000000000002c0000000000000057800000000000004f000de3000060006680006700358a00ad000000000000027000000000000004d00003200005d003680000000000001300000000000000258006b180002d0032400000000000009400000000000001240000bc00015c00d2000000000000048000000000000008e00000000000001180000b000014c00920000000000000450000000000000088000000000000010c0000000000000210000000000000041000000000000008000000000000000fc00000000000001f000000000000003d000000000000007800000000000000ec00000000000001d0000000000000039000000000000007000000000000000dc0000000000000120000f1800017800640001b0002c5000a800000000000008c00000000000001100000cc0001600034000000000000042000000000000008000000000000000f80000b4000140002400000000000003c000000000000007400000000000000e000000000000001b0000000000000034000000000000006400000000000000c000000000000000b000000000000001400001400001e00010000000000000048000000000000008000000000000000e0000000000000004
  | 1 => 0x35c20000000000006984000000000000b308000000000001ae080000000000034c10000000000006b80000000000000d300000000000001adf80000000000034bf0000000000006b7c000000000000d2f8000000000001ade00000000000035bb0000000000006b74000000000000d6e4000000000001adb80000000000035b60000000000006b6a000000000000d6cc000000000001ad900000000000035b0000000000000015600000000000002a800015a1b671046dc0000000000006c20000000000000b84000000000000130800000000000005480000000000000a80000000000000d82000000000000170400000000000026080000000000000a7000000000000014c0000000000001b000000000000002e000000000000004c0000000000000014a000000000000029000000000000035f80000000000005bf000000000000097e0000000000001af80000000000002df00000000000004be00000000000001440000000000001af00000000000002de00000000000000a10000000000000d7600000000000016ec00000000000005000000000000006ba0000000000000b740000000000001ae40000000000002dc800000000000009e0000000000000d6e00000000000016dc00000000000004e80000000000006b60000000000000b6c0000000000001ad40000000000002da800000000000009b0000000000000d6600000000000016cc00000000000035900000000000005b20000000000000d6000000000000016c0000000000000049800000000000009200004c00d9c402370000000000000244000000000000048000000000000008f00000000000001840000000000000238000000000000046800000000000008c0000000000000116000000000000022800000000000006080000000000000890000000000000110000000000000021c0000000000000430000000000000085000000000000018000000000000002100000000000000418000000000000082000000000000017e00000000000002f800000000000003f000000000000007d00000000000000f800000000000002f000000000000003d800000000000007a00000000000000f200000000000002ec00000000000003c0000000000000077000000000000017400000000000002e4000000000000039800000000000007200000000000000e200000000000002dc000000000000038000000000000006f000000000000016c00000000000002d4000000000000035800000000000006a000000000000016600000000000002c8000000000000058000000000000006000000000000000be000066003388008e00000000000002f000000000000005d00000000000000b8000000000000016c00000000000002d000000000000005900000000000000b0000000000000015c00000000000002b000000000000005500000000000000a8000000000000014c000000000000029000000000000005100000000000000a0000000000000012c00000000000002500000000000000490000000000000090000000000000011c0000000000000230000000000000045000000000000008800000000000000fc00000000000001f000000000000003d000000000000007800000000000000e0000000000000017800000000000002e00001a8001c4000900000000000000b4000000000000016000000000000002b000000000000005400000000000000a40000000000000140000000000000027000000000000004c0000000000000094000000000000010000000000000001f000000000000003c000000000000007400000000000000c8000000000000010000000000000001e0000000000000038000000000000006800000000000000c00000000000000100000000000000008
  | 2 => 0x35c30000000000006986000000000000b30c000000000001ae100000000000034c20000000000006b82000000000000d304000000000001ae000000000000034c00000000000006b7e000000000000d2fc000000000001ade80000000000035bc0000000000006b76000000000000d6e8000000000001adc00000000000035b70000000000006b6c000000000000d6d0000000000001ad980000000000035b1000000000000015c00000000000002b400000000000005600000000000006c30000000000000b86000000000000130c00000000000005580000000000000aa0000000000000d84000000000000170800000000000026100000000000000a900000000000001500000000000001b040000000000002e080000000000004c1000000000000014e000000000000029800000000000036000000000000005c000000000000009800000000000001afc0000000000002df80000000000004bf00000000000001460000000000001af40000000000002de80000000000000a20000000000000d7800000000000016f000000000000005080000000000006bb0000000000000b760000000000001ae80000000000002dd000000000000009f0000000000000d7000000000000016e000000000000004f00000000000006b70000000000000b6e0000000000001ad80000000000002db000000000000009c0000000000000d6800000000000016d000000000000035980000000000005b30000000000000d6200000000000016c400000000000004c8000000000000098000000000000012e000000000000025800000000000004a80000000000000940000000000000186000000000000024c00000000000004900000000000000910000000000000120000000000000023c000000000000061000000000000008e000000000000011a0000000000000230000000000000045800000000000008a0000000000000182000000000000021c0000000000000430000000000000085000000000000018000000000000002fc000000000000040800000000000008000000000000000fe00000000000002f400000000000003f000000000000007d00000000000000f800000000000002f000000000000003d0000000000000079000000000000017600000000000002e800000000000003b000000000000007500000000000000e800000000000002e00000000000000390000000000000071000000000000016e00000000000002d8000000000000036800000000000006c000000000000016800000000000002cc000000000000058800000000000006700000000000000cc0000000000000194000000000000032000000000000006300000000000000c40000000000000184000000000000030000000000000005f00000000000000bc000000000000017400000000000002e000000000000005b00000000000000b0000000000000015c00000000000002b000000000000005500000000000000a2000000000000013c000000000000027000000000000004d000000000000009800000000000001280000000000000248000000000000048000000000000008a00000000000001080000000000000208000000000000040000000000000007a00000000000000e400000000000001b0000000000000035000000000000006800000000000000cc0000000000000190000000000000031000000000000006000000000000000b4000000000000016000000000000002b0000000000000054000000000000009800000000000001180000000000000220000000000000042000000000000007800000000000000d000000000000001400000000000000260000000000000048000000000000008800000000000000d0000000000000012000000000000000c
  | 3 => 0x6dbc70000000000cdb78800000000015b6f10000000000036d63800000000066dac400000000000da58e00000000019b4b1000000000003496380000000006692c4000000000009258e0000000001924b10000000000036ce3800000000006d1c700000000000d238e000000000012471c0000000000364e380000000000689c7000000000009138e000000000019271c0000000000224e380000000000249c7000000000001b78e0000000000336f10000000000056de200000000000000ad000000000000015800000000001b6f10000000000006d6380000000000cdac400000000000001540000ad0db388236e000000000036d62000000000000d2c7000000000019a58800000000000002a00001541b471046d400000000006d2c4000000000001258e0000000000324b1000000000000005300002a0348e208d280000000000d2588000000000000029000014c12471044940000000000492c4000000000001b38e06dbc6000156336d00015c1b6b1456da00000000000d1c7036d630000a919b48000ab0da58a2b690000000000048e381b4b18000538cd24000548692c515a48692c600014a324900014e124b14549200000000000c9c7036ce30000a219b28000a30da38a2b650000000000044e381b4718000508cd14000510691c515a28691c60001403245000142124714548a0000000000049c70364e300009e199280009f0d138a2b250d138c000274644a000278244e28a894324e300009b189280009c08938a2925000000000000de38000000000019bc4000000000002b788000000000000026000000000000004b800000000000dbc400000000000001280000000000006b1c00000000000cd62000000000000009200004c00d9c402370000000000036b1000000000000004780000000000012c70000000000032588000000000000023400012403471008d400000000000d2c40000000000000114000000000000022000011a02471008940000000000092c4000000000000010a0000000000000208000000000000ce38036f1800049819b40004c80dac502b6800096000120036d0000000000008e38036b1800047019a40004980d2c502b4800091000116036901a58c0002240c9200023804962815240004600008601a480008700010602490000000000004e380367180003f019940004080d1c502b28000800000f8036501a38c0001ec0c8a0001f8048e2815140003e80007901a280007a0000ee024501938c0001cc0c4a0001d8044e2814940003a80007101928000720000de02250000da0001a8024a0000000000003c70000000000006788000000000000af1000000000000003300000000000000650000000000003788000000000000018800000000000016380000000000032c400000000000000be000066003388008e000000000000d62000000000000005c00000000000000b200005f002388008a000000000000962000000000000005600000000000000a4000000000000071c00378c000180019a00019c00d62802b40003200005d0036801ac60000b400c90000c0004b1401520001780002b801a40002c00005300248019c600009600c500009e004714014a000138000248019400025000046002280004200007c002500000000000006380000000000006c40000000000000b8800000000000000d400000000000001a00000000000003c4000000000000006200000000000000b800006a00071000240000000000002c40000000000000056000000000000009c00078c0000bc00320000d800162800540001980002c000680002d000050000900004600007c000a000000000000016000000000000002a0000000000000310000000000000009000000000000000e00000a00000f00008000000000000010
  | 4 => 0x66dbc500000000000db78e00000000011b6f14000000000336d62800000000006dac70000000000cda58a00000000001b4b1c00000000033496280000000000692c70000000000c9258a0000000000124b1c000000000336ce2800000000066d1c50000000000cd238a00000000019247140000000003364e280000000006689c50000000000c9138a00000000019927140000000003224e280000000006249c5000000000019b78a0000000000036f1c000000000046de280000000000000ae00000000000db78a00000000000002b0000000000066d62800000000000dac7000000000000015600000000001b6b1400015a1b671046dc0000000000cd2c5000000000001a58e00000000000002a400000000003696280002a8368e208da800000000019258a0000000000024b1c00000000000005380000000000692c50000540691c411a500000000000002940000000000249628000298248e20892800000000019b38a000000000000028c000000000036ce280000000000cd1c5000000000000014400000000001b47140000000000648e280000000000000a100000000000d238a00000000000002800000000000248e280000000000cc9c5000000000000013e00000000001b27140000000000644e2800000000000009e00000000000d138a00000000000002740000000000244e280000000000c49c50000000000000138000000000019271400000000000004d80000000000449c50000000000000134000000000009271400000000000cde28000000000001bc7000000000002378a0000000000000264000000000006de28000000000000097000000000000012a0000000000066b14000000000000d638000000000000093000000000001b58a00009801b388046e00000000000004800000000000192c5000000000000258e00000000000002380000000000069628000248068e2011a800000000000011600000000000002240000000000049628000234048e20112800000000000010c000000000000020c00000000000cce28000000000000081000000000001b38a00000000000001fc00000000000c8e2800000000000007e000000000001a38a00000000000001f000000000000003d80000000000091c500000000000000f200000000000001dc00000000000c4e28000000000000076000000000001938a00000000000001d000000000000003980000000000089c500000000000000e200000000000001bc00000000000003700000000000049c500000000000000d800000000000001a800000000000003400000000000033c5000000000000078e0000000000008f140000000000000338000000000001bc500000000000000ca000000000000018c00000000000196280000000000002c700000000000000c00000000000006b140000cc006710011c00000000000005d00000000000000b40000000000004b140000be004710011400000000000005700000000000000a6000000000000c71400000000000002780000000000019c5000000000000009a000000000000012c0000000000008e28000000000000049000000000000008c000000000000010c0000000000004e28000000000000041000000000000007c00000000000000e800000000000036280000000000000c7000000000000098a00000000000000d80000000000001e28000000000000034000000000000006400000000000000bc00000000000016280000d4000e20004800000000000005800000000000000a000000000000001200000000000001c50000000000000044000000000000007c00000000000000d8000000000000017000000000000018a0000000000000054000000000000009800000000000000f00000000000000140000000000000014
  | 5 => 0x56dbc600000000008db78c00000000001b6f1c0000000002b6d63000000000046dac60000000000ada58c00000000011b4b180000000002b496300000000004692c60000000000a9258c0000000001124b180000000002b6ce3000000000056d1c60000000000ad238c00000000015247180000000002b64e300000000005689c60000000000a9138c00000000015927180000000002a24e300000000005249c6000000000015b78c0000000000236f18000000000006de3800000000006dbc6000000000000015c00000000000002b4000000000056d63000000000008dac600000000000db58c00000000000002ac00000000000005500000000000ad2c6000000000011a58c00000000001b4b1800000000000005480000000000000a8000000000015258c0000000000224b1800000000003496300000000000000a7000000000000014c0000000000124b1800000000000005280000000000000a4000000000015b38c00000000001b671800000000000005180000000000ad1c600000000000da38c00000000000002880000000000548e300000000000691c60000000000000142000000000012471800000000000005000000000000ac9c600000000000d938c000000000000027c0000000000544e300000000000689c6000000000000013c000000000012271800000000000004e80000000000a49c600000000000c938c00000000000002700000000000224e3000000000000009b000000000004938c000000000000026800000000000ade30000000000011bc6000000000000378e0000000000036f1800000000000004c8000000000000098000000000000012c0000000000056b18000000000008d63000000000000dac60000000000000126000000000000024800000000000004880000000000152c6000000000002258c0000000000034b18000000000000047000000000000008d00000000000001180000000000024b180000000000000448000000000000088000000000000010e000000000000021000000000000ace3000000000000d9c60000000000000102000000000000020000000000000a8e3000000000000d1c600000000000000fc00000000000001f40000000000048e3000000000000007b00000000000000f400000000000001e000000000000a4e3000000000000c9c600000000000000ec00000000000001d40000000000044e3000000000000007300000000000000e400000000000001c00000000000024e3000000000000006e00000000000000da00000000000001ac0000000000000348000000000002bc6000000000000478c0000000000000f1c000000000000de3000000000000006700000000000000cc000000000000019000000000000156300000000000022c6000000000000358c000000000000018000000000000002f800000000000005e000000000000258c000000000000016800000000000002c800000000000005800000000000000a8000000000000a718000000000000ce3000000000000004f000000000000009c0000000000004718000000000000025800000000000004a000000000000008e00000000000027180000000000000218000000000000042000000000000007e00000000000000ec0000000000002e300000000000004c6000000000000018e0000000000000f1800000000000001b000000000000003500000000000000660000000000000b18000000000000017800000000000002e000000000000005a00000000000000a40000000000000e300000000000000240000000000000046000000000000008000000000000000e00000000000000c6000000000000002e000000000000005800000000000000a000000000000001000000000000000160000000000000018
  | _ => 0

def route (w : Word) (r : ℕ) : Bool :=
  let u := takeW 5 ((r / 4) % 32768)
  let a := (r >>> 17) % 8388608
  let b := r >>> 40
  match r % 4 with
  | 0 => direct w (r / 4)
  | 1 => w.isPerm (term u 0) && direct (term u 1) a && direct (term u 2) b
  | 2 => w.isPerm (term u 1) && direct (term u 0) a && direct (term u 2) b
  | _ => false

def pathData (g : G) (j : K) := (routeData g.val >>> (63 * j.val)) % 9223372036854775808

set_option maxHeartbeats 6000000 in
lemma borders : allF (fun g : G => allF (fun j : K =>
    route (g :: rep j) (pathData g j))) = true := by decide +kernel

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f : Frame h B} {I : Ideal A}

def legal (f : Frame h B) (J : Ideal A) (w : Word) :=
  high f J w.length (wordVal f.z w)

lemma legal_perm {v w : Word} (e : v.Perm w) (t : legal f I w) : legal f I v := by
  rw [legal, word_perm _ e, e.length_eq]
  exact t

lemma legal_basic (H : Stage f I) (hc : centered f (nxt h I)) (w : Word) (r : ℕ)
    (d : direct w r = true) : legal f (nxt h I) w := by
  unfold direct at d
  dsimp only at d
  split at d
  · apply legal_perm (List.isPerm_iff.mp d)
    exact high_bas _ _ _
  · split at d
    · apply legal_perm (List.isPerm_iff.mp d)
      rw [legal, word_add, List.length_append, pw5_len, Nat.add_comm]
      exact filtered_word_up H.ok _ (pent_step H hc _) (pent_van f _)
    · split at d
      · apply legal_perm (List.isPerm_iff.mp d)
        rw [legal, word_add, List.length_append, Nat.add_comm]
        have e (i : T) : wordVal f.z (yi2 i) = ys f i ^ 2 := by
          simp [yi2, ys, wordVal, pow_two]
        rw [e]
        exact filtered_word_up H.ok _ (sq_up H _) (square_van _ _)
      · apply legal_perm (List.isPerm_iff.mp d)
        rw [legal, word_add, List.length_append, Nat.add_comm]
        have e : wordVal f.z y3 = tri f := by simp [y3, tri, ys, wordVal, mul_assoc]
        rw [e]
        exact filtered_word_up H.ok _ (kill_next H hc).2 (tri_van f)

lemma legal_term (u : Word) (i : T) :
    legal f I (term u i) ↔ high f I (2+u.length) (wordVal f.z u * (xs f i * ys f i)) := by
  rw [legal, term, word_add, List.length_append, Nat.add_comm]
  simp [wordVal, xs, ys]

lemma legal_route (H : Stage f I) (hc : centered f (nxt h I)) (w : Word) (r : ℕ)
    (d : route w r = true) : legal f (nxt h I) w := by
  let u := takeW 5 ((r / 4) % 32768)
  have he := filtered_word_up H.ok u (kill_next H hc).1 (quad_van f)
  let a := (r >>> 17) % 8388608
  let b := r >>> 40
  unfold route at d
  dsimp only at d
  split at d
  · exact legal_basic H hc _ _ d
  · obtain ⟨d1,d2⟩ := (Bool.and_eq_true _ _).mp d
    obtain ⟨d0,d1⟩ := (Bool.and_eq_true _ _).mp d1
    apply legal_perm (List.isPerm_iff.mp d0)
    apply (legal_term u 0).mpr
    have e1 := (legal_term u 1).mp (legal_basic H hc _ a d1)
    have e2 := (legal_term u 2).mp (legal_basic H hc _ b d2)
    have e := (he.sub e2).sub e1
    rw [quad, mul_add, mul_add, add_sub_cancel_right, add_sub_cancel_right] at e
    exact e
  · obtain ⟨d1,d2⟩ := (Bool.and_eq_true _ _).mp d
    obtain ⟨d0,d1⟩ := (Bool.and_eq_true _ _).mp d1
    apply legal_perm (List.isPerm_iff.mp d0)
    apply (legal_term u 1).mpr
    have e1 := (legal_term u 0).mp (legal_basic H hc _ a d1)
    have e2 := (legal_term u 2).mp (legal_basic H hc _ b d2)
    have e := (he.sub e2).sub e1
    rw [quad, mul_add, mul_add, add_sub_cancel_right, add_sub_cancel_left] at e
    exact e
  · contradiction

lemma next_stage (H : Stage f I) (hc : centered f (nxt h I)) : Stage f (nxt h I) where
  ok := by
    intro g j
    have v := legal_route H hc (g :: rep j) (pathData g j) (fromF (fromF borders g) j)
    rw [legal, word_cons, List.length_cons] at v
    exact v
  two := (kill_squares H).1
  le := Ideal.mul_le_right
  squares := (kill_squares H).2

end
end SixVariables

namespace SixVariables

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f g : Frame h B} {I : Ideal A} {x y : B} {n : ℕ}

lemma van.scale (hx : van f I x) (a : A) : van f I (a • x) := by
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_left _ (hx i)

lemma van.raise (hx : van f I x) {a : A} (ha : a ∈ RingHom.ker h) :
    van f (nxt h I) (a • x) := by
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact Ideal.mul_mem_mul (hx i) ha

lemma van.sum {ι : Type} {s : Finset ι} {v : ι → B} (hv : ∀ i ∈ s, van f I (v i)) :
    van f I (∑ i ∈ s, v i) := by
  intro j
  rw [map_sum, Finset.sum_apply]
  exact I.sum_mem fun i hi => hv i hi j

lemma van.mul_diff {u v : B} (hx : van f I (x-y)) (hu : van f I (u-v)) :
    van f I (x*u-y*v) := by
  rw [show x*u-y*v = u*(x-y)+y*(u-v) by ring]
  exact (hx.mul _).add (hu.mul _)

def nearby (f g : Frame h B) (I : Ideal A) : Prop :=
  ∀ i, van f I (g.z i - f.z i)

lemma nearby.word (w : Word) (p : nearby f g I) :
    van f I (wordVal g.z w - wordVal f.z w) := by
  induction w with
  | nil => rw [show wordVal g.z [] = wordVal f.z [] by rfl, sub_self]; exact van.zero _ _
  | cons i w ih =>
    rw [word_cons, word_cons]
    exact (p i).mul_diff ih

lemma van.coeff (x : B)
    (hp : ∀ i, van f I (f.u x i • (bas g i - bas f i))) (j : K) :
    f.u x j - g.u x j ∈ I := by
  have v : van f I (∑ i, f.u x i • (bas g i - bas f i)) :=
    van.sum fun i _ => hp i
  simp only [smul_sub, Finset.sum_sub_distrib, split_sum] at v
  have r := v.transfer g j
  rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply] at r
  simpa [map_smul, bas_at] using r

lemma nearby.coeff (p : nearby f g I) (x : B) (j : K) : f.u x j - g.u x j ∈ I :=
  van.coeff _ (fun i => (p.word (rep i)).scale _) j

lemma nearby.coeff2 (p : nearby f g I) (hx : van f (RingHom.ker h) x) (j : K) :
    f.u x j - g.u x j ∈ nxt h I :=
  van.coeff _ (fun i => (p.word (rep i)).raise (hx i)) j

lemma nearby.stay (p : nearby f g I) (hx : high f I n x) : high g I n x := by
  intro j hj
  have v := I.sub_mem (hx j hj) (p.coeff x j)
  rwa [sub_sub_cancel] at v

lemma nearby.shift (p : nearby f g I) (hx : high f I n x) (hy : van f I (y-x)) :
    high g I n y := by
  have e := p.stay ((hy.high n).add hx)
  rwa [sub_add_cancel] at e

lemma nearby.free (p : nearby f g I) (hx : high f I 3 (evenFree f x)) (hy : van f I (y-x)) :
    high g I 3 (evenFree g y) := by
  intro j hj
  rw [evenFree_at]
  split
  · exact I.zero_mem
  · rename_i e
    have v := hx j hj
    rw [evenFree_at, if_neg e] at v
    have hp := I.sub_mem v (p.coeff x j)
    rw [sub_sub_cancel] at hp
    have hd := hy.transfer g j
    rw [map_sub, Pi.sub_apply] at hd
    have vv := I.add_mem hd hp
    rwa [sub_add_cancel] at vv

lemma nearby.keep (p : nearby f g I) (H : Stage f I) : Stage g I where
  ok z j := p.shift (H.ok z j) ((p z).mul_diff (p.word (rep j)))
  two := H.two
  le := H.le
  squares i := by
    apply p.free (H.squares i)
    simp only [pow_two, ys]
    exact (p (yy i)).mul_diff (p (yy i))

end
end SixVariables

namespace SixVariables

def mate (k : G) : G := Fin.ofNat 6 (k.val + 3)

lemma gen_inj (a b : G) : gen a = gen b ↔ a = b := by
  simp [gen, Fin.ext_iff]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {h : A →+* F} {f g : Frame h B} {I : Ideal A}

def lin (f : Frame h B) (k : G) := f.u (quad f) (gen k)
def translate (f : Frame h B) (k : G) := f.z k - lin f (mate k) • (1:B)

lemma lin_low (H : Stage f I) (k : G) : lin f k ∈ I :=
  H.ok.quad (gen k) (by rw [deg_gen]; decide)

lemma shift_red (H : Stage f I) (i : G) : red h f.u (translate f i) = e (gen i) := by
  have a : h (lin f (mate i)) = 0 := H.le (lin_low H _)
  rw [← gen_red f i]
  funext k
  simp [red, translate, a]

lemma at_gen (f : Frame h B) (i k : G) : f.u (f.z i) (gen k) = if i = k then 1 else 0 := by
  rw [← bas_gen, bas_at]; simp only [gen_inj]

lemma one_gen (f : Frame h B) (k : G) : f.u 1 (gen k) = 0 := by
  have t : (0 : K) ≠ gen k := by
    intro e
    have := congrArg Fin.val e
    simp [gen] at this
  rw [← bas_zero f, bas_at, if_neg t]

lemma shift_pair (f : Frame h B) (i j k : G) :
    f.u (translate f i * translate f j) (gen k) =
      f.u (f.z i * f.z j) (gen k) -
        (if i = k then lin f (mate j) else 0) -
        (if j = k then lin f (mate i) else 0) := by
  rw [translate, translate, sub_mul, mul_sub, mul_sub, mul_smul_comm,
    smul_mul_assoc, smul_mul_smul_comm, one_mul, one_mul, mul_one]
  simp [at_gen, one_gen]

lemma exact_center (f g : Frame h B) (e : g.z = translate f) (k : G) :
    f.u (quad g) (gen k) = 0 := by
  have a : lin f k = f.u (f.z (xx 0) * f.z (yy 0)) (gen k) +
      f.u (f.z (xx 1) * f.z (yy 1)) (gen k) +
      f.u (f.z (xx 2) * f.z (yy 2)) (gen k) := by simp [lin, quad, xs, ys]
  simp only [quad, xs, ys, e, map_add, Pi.add_apply, shift_pair]
  have z : ∀ i j k l m n b c d t : A, i+j+k = t → b+c+d+l+m+n = t →
      i-b-c+(j-d-l)+(k-m-n) = 0 := by
    intro i j k l m n b c d t ht hu
    linear_combination ht - hu
  refine z _ _ _ _ _ _ _ _ _ _ a.symm ?_
  fin_cases k <;> norm_num [xx, yy, mate, Fin.ext_iff, Fin.ofNat]

-- Each step may use a different monomial basis. No convergence of
-- these choices and no completeness of the local ring is needed.
lemma next_exists [IsLocalRing A] (H : Stage f I) :
    ∃ g : Frame h B, Stage g (nxt h I) := by
  obtain ⟨g,e⟩ := build_frame f.toSeed (translate f) (shift_red H)
  have p : nearby f g I := by
    intro k
    rw [e, translate, sub_right_comm, sub_self]
    have v := van.scalar (f := f) (lin_low H (mate k)) (1:B)
    exact (van.zero _ _).sub v
  refine ⟨g, next_stage (p.keep H) ?_⟩
  intro k
  have a := p.coeff2 ((quad_van g).transfer f) (gen k)
  rwa [exact_center f g e k, zero_sub, Ideal.neg_mem_iff] at a

lemma noetherian_two [IsLocalRing A] [IsNoetherianRing A] (s : Seed h B) : (2:A) = 0 := by
  let M := RingHom.ker h
  have pp (n : ℕ) : ∃ f : Frame h B, Stage f (M ^ (n + 1)) := by
    induction n with
    | zero =>
      obtain ⟨g⟩ := init_frame s
      rw [zero_add, pow_one]
      exact ⟨g, stage0 g⟩
    | succ n ih =>
      obtain ⟨f,H⟩ := ih
      rw [pow_succ M (n+1)]
      exact next_exists H
  have u : (2:A) ∈ ⨅ n : ℕ, M ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (pp n).choose_spec.two
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M (RingHom.ker_ne_top h)] at u
  exact u

end
end SixVariables

namespace SixVariables

section
variable {R A : Type} [CommRing R] [CommRing A]

def baseChange (a : R →+* A) (t : Model R) : Model A where
  v i := a (t.v i)
  d i j k := a (t.d i j k)
  symm i j k := congrArg a (t.symm i j k)
  assoc i j k l := by
    simpa only [map_sum, map_mul] using congrArg a (t.assoc i j k l)
  unit i j := by
    simpa only [map_sum, map_mul, apply_ite a, map_one, map_zero] using congrArg a (t.unit i j)

lemma restricted (a : R →+* A) (inj : Function.Injective a)
    (t : Model A) (v : K → R) (d : K → K → K → R)
    (hv : ∀ i, a (v i) = t.v i) (hd : ∀ i j k, a (d i j k) = t.d i j k) :
    ∃ w : Model R, baseChange a w = t := by
  have hc (i j k : K) : d i j k = d j i k := by
    apply inj
    rw [hd, hd, t.symm i j k]
  have ha (i j k l : K) : ∑ m, d i j m * d k m l = ∑ m, d i k m * d j m l := by
    apply inj
    simp only [map_sum, map_mul, hd, t.assoc i j k l]
  have he (i j : K) : ∑ m, d i m j * v m = if i = j then 1 else 0 := by
    apply inj
    simp only [map_sum, map_mul, hd, hv, t.unit, apply_ite a, map_one, map_zero]
  refine ⟨⟨v,d,hc,ha,he⟩, ?_⟩
  have av : (fun i => a (v i)) = t.v := funext hv
  have ad : (fun i j k => a (d i j k)) = t.d :=
    funext fun i => funext fun j => funext (hd i j)
  simp only [baseChange, av, ad]

lemma descend (t : Model A) :
    ∃ S : Subring A, IsNoetherianRing S ∧ ∃ w : Model S, baseChange S.subtype w = t := by
  let c (p : K × K × K) := t.d p.1 p.2.1 p.2.2
  let s := Set.range t.v ∪ Set.range c
  let S := Subring.closure s
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let v (i : K) : S := ⟨t.v i, Subring.subset_closure (s := s) (Or.inl ⟨i,rfl⟩)⟩
  let d (i j k : K) : S :=
    ⟨t.d i j k, Subring.subset_closure (s := s) (Or.inr ⟨(i,j,k),rfl⟩)⟩
  refine ⟨S, is_noetherian_subring_closure _ hs, ?_⟩
  exact restricted S.subtype Subtype.val_injective t v d (fun _ => rfl) (fun _ _ _ => rfl)

lemma at_prime [IsNoetherianRing R] [IsLocalRing A]
    (a : R →+* A) (h : A →+* F) (w : Model R)
    (hv : ∀ i, h (a (w.v i)) = if i = 0 then 1 else 0)
    (hd : ∀ i j k, h (a (w.d i j k)) = tab i j k) : (2:A) = 0 := by
  let p := RingHom.ker (h.comp a)
  have : p.IsPrime := RingHom.ker_isPrime (h.comp a)
  let L := Localization.AtPrime p
  have : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L p
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  have hu (x : p.primeCompl) : IsUnit (a x.val) :=
    local_unit h (show (h.comp a) x.val ≠ 0 from Ideal.mem_primeCompl_iff.mp x.property)
  let b : L →+* A := IsLocalization.lift hu
  let v := baseChange (algebraMap R L) w
  have e (x : R) : b (algebraMap R L x) = a x := IsLocalization.lift_eq hu x
  have hv' (i : K) : (h.comp b) (v.v i) = if i = 0 then 1 else 0 := by
    change h (b (algebraMap R L (w.v i))) = _
    rw [e, hv]
  have hd' (i j k : K) : (h.comp b) (v.d i j k) = tab i j k := by
    change h (b (algebraMap R L (w.d i j k))) = _
    rw [e, hd]
  obtain ⟨s⟩ := seedModel v hv' hd'
  simpa only [map_ofNat, map_zero] using congrArg b (noetherian_two s)

lemma obstruction [IsLocalRing A] (h : A →+* F) (t : Model A)
    (hv : ∀ i, h (t.v i) = if i = 0 then 1 else 0)
    (hd : ∀ i j k, h (t.d i j k) = tab i j k) : (2:A) = 0 := by
  obtain ⟨S,hS,w,rfl⟩ := descend t
  have : IsNoetherianRing S := hS
  exact at_prime S.subtype h w hv hd

end
end SixVariables

open SixVariables
theorem OMA.solution : OMA.R_mo_105865_R1_H2_R1.H2 := by
  refine ⟨175, by decide, tab, tab_comm, tab_assoc, tab_unit, ?_⟩
  intro A _ _ h v d hv hd hc ha he
  exact obstruction h ⟨v,d,hc,ha,he⟩ hv hd
