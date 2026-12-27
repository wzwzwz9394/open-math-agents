import OMAStatements.S_oeis_a250896

namespace OMAA250896Helpers
open OMA.S_oeis_a250896 Finset
abbrev R := Fin 7 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := Blk a c b e
instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance

abbrev Edge (u v : R) : Prop := ∀ i : Fin 6, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  unfold a count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, f ![x0, x1, x2, x3, x4, x5, x6] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] := by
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
  f ![x0, x1, x2, x3, x4, x5, x6] else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) then f ![x0, x1, x2, x3, x4, x5, x6] else 0) = _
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
  let i0 := (0x52469c8d1819ee335895a928398a418820 >>> (5*(((r 0).val*3+(r 1).val)*3+(r 2).val))) % 32
  let i1 := (0x29986a261a79869631a48c68a01a18067de19d7156da1996155d65544864d21914063ce18d3092ca2481c61440c2040 >>> (6*(i0*3+(r 3).val))) % 64
  let i2 := (0x25c70d2a386931c3488e1a3430d16186890c3427e1a0bf0d01f867cf033d7819dba0ce5c2a6ed43366a19a330cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i1*3+(r 4).val))) % 128
  let i3 := (0xfde437df21be790defc86f5e4378e81bbf40ddba06ebd0373de1b96f0dc7786e1bc36ed61b6eb0db3586d5a0369d01b3e60d9724bc780362c01b0e00d7ee86bd7435cb61ad599762b06af58355a81a9d297468069f3a5cd992e5460d2630691183478c1a2c20d1210687083417c1a03e0cfdf067aec33c7619d390ce1baa6cd033568199a60cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i2*3+(r 5).val))) % 128
  (0xbf3600bb3600b23600a936009436007736009322009022008b22007622005f2200c54100be4100b34100a64100844100c75400bd5400ac54008e5400c85d00b45d00955d00c66300a56300c16800ae8302ab3100a031008c3100693100b63700963700783700b84200854200af55009966029123007a2300602300a232006a32009b3900885a027218004718007e25006d3d024b0c004d2c021d1102c03800b53800aa3800973800793800761700711700651700451700c34300b74300a74300864300c45600ad56008f5600c25e00985e00bc6400a875039224007b2400612400a333009c3a00895b037319004819007f26006e3e034c0d004f2d031e1203b13300a133008d33006b3300580b00460b00350b00b93b009a3b007c3b00ba4400874400b057009d6704741a00491a008028006f3f044e0e00512e041f13049e27007d27006227002a08001c0800a434006c34009f3c008a5c05500f00522f05201405811b004a1b000901008229007040062115065910005330072b160a >>> (8*(i3*3+(r 6).val))) % 256

-- Each length has its own bit width. The pair gives its bit offset and width.
def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else
    let (p,b) := [(0,6), (1206,8), (2814,10), (4824,12), (7236,14), (10050,16), (13266,17), (16683,19), (20502,20), (24522,22)].getD (i-1) (0,0)
    ((0x8ffa1620388904a41e3f9fa7be7e5ec50ac2462221a378ba4d161e717b3f07b7f4a435f424514ae22fa7fcec13193c968c10fbc085eb621e1fd84967d078031fc1dbabf7284b85c7836e09df76156fe82434312551c175068f4640687510cbff853efc9feef86e7bc0c7ba86461405cf429ed258157666239a1f1258380fc237b443b45b1c910c32f2c080c0c4127d0410080052e107e201dd320013dc555dd0b97f845a83040cc00045c9a24d8698100bca6873b240e1ddc1a1c206e5fd131d8973959fdd551f1c3850588091008585da132b5c22e870409781b911045ca808d00000d757eeea13cecc332cf05c7ac0032693d4b07868713638c22b3f1838dc25a8a045af008c9202fc01a7be108735c0028b042fa809c000bf00c12e0b023090001fa0356b4079006f00cc4a70006fed1e4b170007c012297027dc003f3f01580215a4419ca204c11e12ca3030fb40dde0815e4a08f1e01016e0e75f01cf8404b67408bb60006e40018c0364740693300bdf0033006e9a845da5a0e6e0015ca6044b2808fa301a4a402f7200cbd801fb90040000011e02d84c04629007ebc00ff66867b05a1a610494c2830003ceb5b91e700039c0dc8301b2640595c01187c01fa5008ca400fec0000cc34edb0a784c1ed4b04f20c08bbb0002c006c8f00d9700231f003f88000295c13543e7a50c3bb823637057600084c901ff080498f00d94802315003f600001f4407d8000420000540971801f0480610c01181802b00003fe80000b0000071528ae2e9716fb6836f395edf34effaf3e6e53028138970d489d7f0ca7d37c80041253b2a235ee50879d4f16cc6fe9c9d2bcc4ed87a4f436032a2767a355485df67c954fb14c8d1e840c687a1042a21af951ca81cc554f8899f358d00b083458e40a100029e2b85006aca6b2b6dcc631063934de44068ae0b5c285524c39fbc6b3f41d808010e46a03c356e80103088a4c4cdf8702301d55c00e3b31358a7db8537a8b4c845b8702f4d02e7fd6ad0f205169e998c08e080950409c08b21478ec8385401d2b02e6941fab41020000afdf91387b69052744297f800a4b09794b9ea47bc303d9bc965203d10c1f94c1009815602363143c170008501d14c118004bb841eb100ff300067c174700da025423c78c0031ef2771f8006581efbc1179407d4809c02b30949daa87622473c684e9a056d782711c39e881cf985a5fc2d5881e9a80fdc8005a400514174040bab805e2405e0250ccc94d445df00270bc1d0740f84c0ba9405e0005ddc03f0002000003ac135e007c9403edc01fde2a0e08e35867f2c41b001b6d63508c002f8173740ba2809b4c07c7003eb803e9401fb8000b851ec84168830e48206080fdc8002440ba0405d4c03e7001f9400095ddc9462c584dd9038ec8240000f1380d8bc07c0405d2803e4c01f700007164d84000dc0004c106600d8480aa3007c1804e0001fe8000280000618f8be4b486878d472e6c01c4b8c9f434f993da68f1e7cb20178513d2557f873549dc5d1e2ec76181795a186dc3fed09d5b0c81d0c018dce6669dd8e8b4685c86105071bd0722818eaa12d19f1f0107e51187c372f2320c112c9136b03eeec253f49ec36f5610841099dd0ad7c2a2862d5008c8808bb60cd862b3741a810035d14cc4178d0019c8d4fd0f9fc2c0841a3d002d5843e440fbc487311151121d415138268f9dbbc81516d835c90020c8850e20c352305c85058e5067e41335c1c5181d4000462a4ba85d18081b90928400835f28f11560180ae1ad387095060c3070b6073e012e02ea210d242006a418be01f000e95e0c3900e580014d04f960610189f18bf400af88c920800a28338703c3403d9408c0368fc1d00e2c608560307afd10794111e02dc7033521113611340184e01c6800242004141372814690172c02b01867e8e5c812ac0113e017d801a43028c202e38055c007c700800002f4100e80da100f7e00fe1691e0d986142861a400185eac42500132097dc09bd8108a01b3201edc0370803f0000521e960316d84b5e067c207190003a813730139401b6401f4000214c0da25d1c3c1d0592d0744006c4c0b2e00cb30138401b4401f00001939fb4000b4000881bd802e240493006c3008c0007f4000240000da21a981369018ad066866d3dba481a5b244c6d413c663c3f7a61a8064699876b8fb990811dcc533732b89e918a01a2a0c8dc7e3548c4c30d99487496568629a4f7310934f7c4c8ee386e2b0e594b0cf4042222fb288232eda31a2fa6cb9ce6093127b1a26299a3d4700a2c7f21ee85e0805343f811450009f8a0b6319e219105c6404634a6030a98f4b8c66837c1125807d7d351f42ae874619d4897763024271f910fc446c16b00f93863301a4001b3699f10e5c632e1f9700cbccf74c658485416be142f44a941894067404181e0aa2d0600a5052141b002b6d0985832c00208109a05503f6bc930025cc7c1b803f4297e0caf03bc01f02133e516f20048f4805d4630260e9e88cb02c6431900c9704b4c18f000e1006603f24118805a302703e8bcaafe39b00ef084b8c15a608bd02ce01364079c0200004a033880bba03c700fcb92e09fcc3c5b146805515ad820078077881fb00dc205d601e000bf403e4002415d688f78381e14400638801700fca0401017b007ac003abc2d1bcc0b2c0439016e005fc023a40a0a03fa017780790002c94ad00120003c16f0099203d60171807c001fa000400005d945b191d8f164ee0d8dcff21861ad7d5f64d23c9e30bfd1ecf45591faa9cc88a354d03c88c89bd8b7587c944831612de8909fd153d0cf8887e852e47acc395987d09364587881b1b19896686c788b383791c3d5581d9268a6b877d0ab947b84964457404a8c6714290807c05df043f8076c74944c7862bc27d0068987e88bc86348892852e43da831dcc6017e6143d48d086df84ee86e386064334c269831342a201740051507d85de4494c34b404c167f086b4686c4a246de437a0297816981bc12af44aec03dc20f817003e0c1d0415f003101ae4124139bc6cc03f5123f402f8201c14d00e2c0d8132206be857f8526044084348301834302518447823701c5c154802a4026818b40ebc0ac008c132d4795855e032681c98114c0ea40aa808a80754040001c013dc09e4073c03e914e06f58564c3d402434f81c016c166c0c740b2009cc0724052403d0007c3b04318c28141e9c152401180c5c0660050c03b80064de844d643f38310c22e014b40d98079c064804f403a0004cba780070003412200f480c70099806c003e8001c000657289165416ff28378ede8b985c1b384428ebc45524f823725148808fb74844d57394d0622ec478c69563573d159bd468cc622190b611839caf339c8622e91ee8340ca8430785be7f458d8720ce442df4e282f08cc420ac76f2574462057c8631b38150284c71622c042b04a1b162f9097a2ccc76218904cf3deda635af8b5c25f87a024d481812c03f412c44470a200e74f287c61a0453c03618652b0c8f01c748ce13f442909a82d8582477802c032f09805490ad824c02342a007a16cb264065c50100880bdc211067817051b485c1c8468a179859612ac4a20eb85950c0829808b807901bc251060813d03e15fb287479c146c29106ac17d04e00f3037008001441d404140d701ed384242874315f03b5429c04207f412e045c100034808d01d801a12b040a0da02c6089003304a409f02200710054f51190853c10d833008a813b02c409a020c06c0040e19005400b06c017204d00f602e007a0018001b30a4fb07876b89a5eb8c9c280b5735385e4a55388a1495f58a5e24d24f457a42f30c76497755074f59c44233a3fb27a7d244130a3e882243d3c03f924683d6a977648e4044634124102e62c33331d20e72e22900dd34727e2e51ae0c36dc3c334a36f27e2421c94a46a75da3703112b22e42921ad18a1b51a11140995972762331f008f6043362d927c2a61b518d10011c6022c907512c0f01b51000ec05f0fb0c460c3242644f705b10b0ca0b10984ee26b22a1f61e91c21a818e15a1b51000ec0d805104b0d509908a06c5b231c2861f00e009f0950860680630400370a506905f03c4f12ae2431d816d40002d0ab06f06a06505b03d03801516213d1180f30ce02306b03e0390340113c61d719815911a0db06c03f03a03503000d40200f00909408207005e04c03a005001c26dcbbe6bbe6bbbb28b8d1b66e1d4a45569c6516e1bd6459169d664b1e49019b7699c56129520f8795484252e795434c131369e2661bb539394f5374acf43bcff2e8883c4e4208f9340e4294736210f3f0f631cbe285475dd503d0e5358d430495240952487216d722f4b229c55530de33cc02ec8c218661997b3b04619c5820c5d1683a1604a5bcf03310c0dc59124440f107290992348e210831ec721e8541444e0c42e1243a0dc2e538df30ca7124390dc340ac2a080220e02909c1d460b9294911f4cc070370a0270982406c1a040611685313045058250641805c0d3347e1c8661684e08c17058150500a4140a01c2e0a8260881e0680400702f6ceaabea29a5a4a1e1e1635e6120de9ddddd5cdc1b1cdd5b5a5a59191896d9169554589615d5135756159555141412d2d2d2119092d28fd08fd04f0e1210904f0e4e4d9211504f4f0ecdcccc8c8c0c0b4b530d8d4d0a8e8d0ccc8b4a8a89c7d28f08c747090848478686514e4d0b870605c5c58b098949490908c8c88786c6c6c64605450504cf4ccbcac4c48484844444048403c3c38c8a89c90847c3c383434343430302c605c585450302c2828282490787068605824202020201cd818143c3834302c280c06db6aaa89e69249238a185e79e79e79e79e71b6db6db6da6996185d65965965555555555555555555545144d34924914514514513cf3cf3cf3cf3cf3cf3cf38e38e38d34d34d34d34d30c30c30b2cb2cb2ca28a28a28a28a2492492492492492492492492492482082082082082081c71c71c61861861861861861861861451451451451451441041041041041041030c3082082082081 >>> (p + b*index r)) % 2^b) % 4194304

abbrev B : ℕ := 9172942849
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 10, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 4194304 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 4194304 := by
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

-- One weighted sum checks all 10 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5, x6] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5, x6] := by
  intro x0
  fin_cases x0 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 10) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 10 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 10 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 4194304 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 10) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 10) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5, x6] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6]
      tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)

lemma recN (n : ℕ) : a (n + 10) + 60 * a (n + 8) + 255 * a (n + 6) + 116 * a (n + 4) = 12 * a (n + 9) + 162 * a (n + 7) + 234 * a (n + 5) + 24 * a (n + 3) := by
  rw [tally 10 (by decide), tally 9 (by decide), tally 8 (by decide), tally 7 (by decide), tally 6 (by decide), tally 5 (by decide), tally 4 (by decide), tally 3 (by decide)]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 10875 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 31215 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 91030 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 265546 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 764315 := (small 5 (by decide)).trans (by decide +kernel)
lemma v6 : a 6 = 2168405 := (small 6 (by decide)).trans (by decide +kernel)
lemma v7 : a 7 = 6060594 := (small 7 (by decide)).trans (by decide +kernel)
lemma v8 : a 8 = 16732140 := (small 8 (by decide)).trans (by decide +kernel)
lemma v9 : a 9 = 45832201 := (small 9 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 9 < n → (a n : ℤ) = 12 * a (n - 1) - 60 * a (n - 2) + 162 * a (n - 3) - 255 * a (n - 4) + 234 * a (n - 5) - 116 * a (n - 6) + 24 * a (n - 7) := by
  rintro (_|_|_|_|_|_|_|_|_|_|n) h <;> try omega
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem closed : ∀ n : ℕ, 2 < n → (a n : ℚ) = (-8787 + 3389 * 2 ^ n + 169 * 3 ^ (3 + n) + (14186 - 99 * 2 ^ (4 + n)) * (n : ℚ) + 36 * (145 + 33 * 2 ^ (1 + n)) * (n : ℚ) ^ 2) / 4 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 10
    · interval_cases n <;> norm_num [v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+10) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+9) (by omega) (by omega), ih (n+8) (by omega) (by omega), ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 3 * (1 - 2*X)^3 * (1-3*X) =
       1 - 12*X + 60*X^2 - 162*X^3 + 255*X^4 - 234*X^5 + 116*X^6 - 24*X^7 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+10) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250896Helpers

open OMA.S_oeis_a250896 OMAA250896Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250896.main :=
  ⟨rec0, gen, closed⟩
